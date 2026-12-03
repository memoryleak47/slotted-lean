module

public import SlottedLean.Completeness.UnionFind

@[expose] public section

/-! Embedding the hashcons of one e-graph into another, up to renaming and equality.
This is how hashcons entries survive rebuilding. -/

namespace Slotted

variable {eg: SlottedEGraph}

-- The keys of the hashcons are weak shapes.
def KeysDense (eg: SlottedEGraph) : Prop := ∀ (k: Node) (e: AppliedId), eg.hashcons[k]? = some e → (weak_shape k).1 = k

theorem dense_of_weak_shape {k: Node} (h: (weak_shape k).1 = k) :
    (∀ i ∈ k.slots, i < (weak_shape k).2.length) ∧ (∀ i < (weak_shape k).2.length, i ∈ k.slots) := by
  have h1 := (weak_shape_spec k).2.1
  have h2 := weak_shape_surj k
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

theorem Node.map_slots_comp (f g: Slot → Slot) (n: Node) : (n.map_slots g).map_slots f = n.map_slots (f ∘ g) := by
  cases n <;> simp [Node.map_slots, AppliedId.map_slots, List.map_map]

theorem map_getD_of_lt {t: List Slot} (f: Slot → Slot) {i: ℕ} (hi: i < t.length) :
    (t.map f).getD i 0 = f (t.getD i 0) := by
  simp [List.getElem?_eq_getElem hi]

theorem map_slots_list_comp {t: List Slot} (f: Slot → Slot) {k: Node} (hk: ∀ i ∈ k.slots, i < t.length) :
    (k.map_slots (t.getD · 0)).map_slots f = k.map_slots ((t.map f).getD · 0) := by
  rw [Node.map_slots_comp]
  exact Node.map_slots_congr k (fun i hi => (map_getD_of_lt f (hk i hi)).symm)

theorem Node.mem_slots_of_child {n: Node} {c: AppliedId} (hc: c ∈ n.children) {s: Slot} (hs: s ∈ c.args) :
    s ∈ n.slots := by
  cases n with
  | Var _ => simp [Node.children] at hc
  | Bind v x =>
    simp only [Node.children, List.mem_singleton] at hc
    subst hc; simp [Node.slots, hs]
  | App f xs =>
    simp only [Node.children] at hc
    simp only [Node.slots, List.mem_flatMap]; exact ⟨c, hc, hs⟩

theorem NodeEQ.map_slots' (hwf: WF eg) (f: Slot → Slot) {A B: Node} (h: NodeEQ eg A B)
    (hA: ∀ s ∈ A.slots, ∀ t ∈ A.slots, f s = f t → s = t) (hB: ∀ s ∈ B.slots, ∀ t ∈ B.slots, f s = f t → s = t) :
    NodeEQ eg (A.map_slots f) (B.map_slots f) := by
  have vA := h.valid_left
  have vB := h.valid_right
  have key : ∀ x y, x ∈ A.children → y ∈ B.children → EQ eg x y →
      EQ eg (x.map_slots f) (y.map_slots f) := by
    intro x y hx hy hxy
    apply hxy.map_slots' hwf f
    · apply (vA x hx).2.1.map_on
      intro s hs t ht e
      exact hA s (Node.mem_slots_of_child hx hs) t (Node.mem_slots_of_child hx ht) e
    · apply (vB y hy).2.1.map_on
      intro s hs t ht e
      exact hB s (Node.mem_slots_of_child hy hs) t (Node.mem_slots_of_child hy ht) e
  cases A <;> cases B <;> simp only [NodeEQ, Node.map_slots] at h ⊢
  · rw [h]
  · exact ⟨by rw [h.1], key _ _ (by simp [Node.children]) (by simp [Node.children]) h.2⟩
  · refine ⟨h.1, ?_⟩
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact forall₂_imp_mem (fun x hx y hy e => key x y (by simpa [Node.children] using hx)
      (by simpa [Node.children] using hy) e) h.2

theorem Grows.refl (eg: SlottedEGraph) : Grows eg eg := ⟨fun _ _ h => h, fun _ _ h => h⟩
theorem Grows.trans {eg1 eg2 eg3: SlottedEGraph} (h12: Grows eg1 eg2) (h23: Grows eg2 eg3) : Grows eg1 eg3 :=
  ⟨fun x y h => h23.eq x y (h12.eq x y h), fun N a h => h23.hc N a (h12.hc N a h)⟩

/-! ## Renaming `HCs` -/

theorem HCs.map (hwf: WF eg) {N: Node} {a: AppliedId} (r: HCs eg N a) (f: Slot → Slot)
    (hf: ∀ s ∈ N.slots, ∀ t ∈ N.slots, f s = f t → s = t) (ha: ∀ s ∈ a.args, s ∈ N.slots) :
    HCs eg (N.map_slots f) (a.map_slots f) := by
  obtain ⟨k, e, t, he, hnd, hlt, hsurj, hsub, hN, hae⟩ := r
  have heargs : ∀ j ∈ e.args, j < t.length := fun j hj => hlt j (hwf.hashcons_slots k e he j hj)
  -- the slots of the instance are slots of `N`.
  have hinst : ∀ s ∈ (k.map_slots (t.getD · 0)).slots, s ∈ N.slots := by
    intro s hs
    rw [slots_map_slots] at hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact hsub _ (by simp [List.getElem?_eq_getElem (hlt i hi), List.getElem_mem])
  have hrd : ∀ s ∈ (rename_dense t e).args, s ∈ N.slots := by
    intro s hs
    simp only [rename_dense, List.mem_map] at hs
    obtain ⟨j, hj, rfl⟩ := hs
    exact hsub _ (by simp [List.getElem?_eq_getElem (heargs j hj), List.getElem_mem])
  refine ⟨k, e, t.map f, he, hnd.map_on (fun s hs t' ht' h => hf s (hsub s hs) t' (hsub t' ht') h),
    by simpa using hlt, by simpa using hsurj, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    rw [slots_map_slots]; exact List.mem_map_of_mem (hsub s' hs')
  · rw [← map_slots_list_comp f hlt]
    exact hN.map_slots' hwf f hf (fun s hs t' ht' h => hf s (hinst s hs) t' (hinst t' ht') h)
  · rw [← rename_dense_map f heargs]
    exact hae.map_slots' hwf f
      (hae.1.2.1.map_on (fun s hs t' ht' h => hf s (ha s hs) t' (ha t' ht') h))
      (hae.2.1.2.1.map_on (fun s hs t' ht' h => hf s (hrd s hs) t' (hrd t' ht') h))

/-! ## Embedding all hashcons entries -/

-- Every hashcons entry of `G` is represented in `F`.
def EmbedAll (G F: SlottedEGraph) : Prop := ∀ (k: Node) (e: AppliedId), G.hashcons[k]? = some e → HCs F k e

theorem getD_range {m i: ℕ} (hi: i < m) : (List.range m).getD i 0 = i := by
  simp [List.getElem?_range hi]

theorem EmbedAll.refl (hwf: WF eg) (hkd: KeysDense eg) : EmbedAll eg eg := by
  intro k e he
  obtain ⟨h1, h2⟩ := dense_of_weak_shape (hkd k e he)
  set m := (weak_shape k).2.length
  have hkv : NodeValid eg k := (hwf.hashcons_valid k e he).2
  have hid : k.map_slots ((List.range m).getD · 0) = k := by
    conv => rhs; rw [← show k.map_slots id = k by cases k <;> simp [Node.map_slots, AppliedId.map_slots]]
    exact Node.map_slots_congr k (fun i hi => getD_range (h1 i hi))
  have hrd : rename_dense (List.range m) e = e := by
    simp only [rename_dense]
    congr 1
    conv => rhs; rw [← List.map_id e.args]
    exact List.map_congr_left (fun j hj => getD_range (h1 j (hwf.hashcons_slots k e he j hj)))
  refine ⟨k, e, List.range m, he, List.nodup_range, by simpa using h1, by simpa using h2,
    fun s hs => h2 s (by simpa using hs), ?_, ?_⟩
  · rw [hid]; exact NodeEQ.refl hwf hkv
  · rw [hrd]; exact EQ.refl hwf (hwf.hashcons_valid k e he).1

-- Lifts `HCs` along an embedding.
theorem HCs.lift {G F: SlottedEGraph} (hwfG: WF G) (hwfF: WF F) (hR: Refines G F) (hE: EmbedAll G F)
    {N: Node} {a: AppliedId} (r: HCs G N a) : HCs F N a := by
  obtain ⟨k, e, t, he, hnd, hlt, hsurj, hsub, hN, hae⟩ := r
  have hke := hE k e he
  have hinj : ∀ s ∈ k.slots, ∀ s' ∈ k.slots, t.getD s 0 = t.getD s' 0 → s = s' :=
    fun s hs s' hs' h => getD_inj_lt hnd s s' (hlt s hs) (hlt s' hs') h
  have hm := hke.map hwfF (t.getD · 0) hinj (fun j hj => hwfG.hashcons_slots k e he j hj)
  obtain ⟨k3, e3, u, he3, hund, hult, husurj, husub, hN3, hae3⟩ := hm
  have hinst : ∀ s ∈ (k.map_slots (t.getD · 0)).slots, s ∈ N.slots := by
    intro s hs
    rw [slots_map_slots] at hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact hsub _ (by simp [List.getElem?_eq_getElem (hlt i hi), List.getElem_mem])
  exact ⟨k3, e3, u, he3, hund, hult, husurj, fun s hs => hinst s (husub s hs),
    (hR.NodeEQ hN).trans hwfF hN3, (hR _ _ hae).trans hwfF hae3⟩

theorem EmbedAll.trans {G1 G2 F: SlottedEGraph} (hwf2: WF G2) (hwfF: WF F) (h12: EmbedAll G1 G2)
    (hR: Refines G2 F) (h2F: EmbedAll G2 F) : EmbedAll G1 F :=
  fun k e he => (h12 k e he).lift hwf2 hwfF hR h2F

theorem grows_of_embed {G F: SlottedEGraph} (hwfG: WF G) (hwfF: WF F) (hR: Refines G F) (hE: EmbedAll G F) :
    Grows G F := ⟨hR, fun _ _ r => r.lift hwfG hwfF hR hE⟩

theorem embed_of_grows {G F: SlottedEGraph} (hwf: WF G) (hkd: KeysDense G) (h: Grows G F) : EmbedAll G F :=
  fun k e he => h.hc k e (EmbedAll.refl hwf hkd k e he)

end Slotted
