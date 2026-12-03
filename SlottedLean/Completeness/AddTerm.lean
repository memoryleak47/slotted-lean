module

public import SlottedLean.Completeness.Closed

@[expose] public section

/-! Adding terms: it only appends e-classes and inserts hashcons entries (`EGExt`),
it represents the added term (`rep_add_term`), and it commutes with renaming (`add_term_rename`). -/

namespace Slotted

variable {input: Input} {eg: SlottedEGraph}

/-! ## Extensions of e-graphs -/

-- `eg'` only appends e-classes and inserts new hashcons entries.
structure EGExt (eg eg': SlottedEGraph) : Prop where
  cls : ∃ l, eg'.uf.classes = eg.uf.classes ++ l
  hc : ∀ (n: Node) (e: AppliedId), eg.hashcons[n]? = some e → eg'.hashcons[n]? = some e

theorem EGExt.refl (eg: SlottedEGraph) : EGExt eg eg := ⟨⟨[], by simp⟩, fun _ _ h => h⟩

theorem EGExt.trans {eg1 eg2 eg3: SlottedEGraph} (h12: EGExt eg1 eg2) (h23: EGExt eg2 eg3) : EGExt eg1 eg3 := by
  obtain ⟨l1, e1⟩ := h12.cls
  obtain ⟨l2, e2⟩ := h23.cls
  exact ⟨⟨l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩, fun n e h => h23.hc n e (h12.hc n e h)⟩

section
variable {eg': SlottedEGraph} (h: EGExt eg eg')
include h

theorem EGExt.num_le : eg.num_classes ≤ eg'.num_classes := by
  obtain ⟨l, e⟩ := h.cls
  simp [SlottedEGraph.num_classes, e]

theorem EGExt.cls_eq {i: ℕ} (hi: i < eg.num_classes) : eg'.cls i = eg.cls i := by
  obtain ⟨l, e⟩ := h.cls
  simp only [SlottedEGraph.cls, e]
  simp [SlottedEGraph.num_classes] at hi
  simp [List.getElem?_append_left hi]

theorem EGExt.arity_eq {i: ℕ} (hi: i < eg.num_classes) : eg'.arity i = eg.arity i := by
  simp [SlottedEGraph.arity, h.cls_eq hi]

theorem EGExt.valid {x: AppliedId} (hx: Valid eg x) : Valid eg' x :=
  ⟨Nat.lt_of_lt_of_le hx.1 h.num_le, hx.2.1, by rw [h.arity_eq hx.1]; exact hx.2.2⟩

theorem EGExt.find_eq (hwf: WF eg) (x: AppliedId) (hx: Valid eg x) : eg'.uf.find x = eg.uf.find x := by
  by_cases hl : x.id = (eg.cls x.id).leader.id
  · rw [find_self hl, find_self (eg := eg') (by rw [h.cls_eq hx.1]; exact hl)]
  · rw [find_step hl, find_step (eg := eg') (by rw [h.cls_eq hx.1]; exact hl), h.cls_eq hx.1]
    exact EGExt.find_eq hwf _ (valid_apply_uf_entry hwf hx)
termination_by (eg.arity x.id, x.id)
decreasing_by exact find_step_decreasing hwf hx hl

theorem EGExt.is_eq_eq (hwf: WF eg) {x y: AppliedId} (hx: Valid eg x) (hy: Valid eg y) :
    is_eq eg' x y = is_eq eg x y := by
  have vx := valid_find hwf x hx
  have hc : eg'.uf.classes[(eg.uf.find x).id]! = eg.uf.classes[(eg.uf.find x).id]! := h.cls_eq vx.1
  simp only [is_eq, UnionFind.is_eq, h.find_eq hwf x hx, h.find_eq hwf y hy, hc]

theorem EGExt.EQ (hwf: WF eg) {x y: AppliedId} (hxy: EQ eg x y) : EQ eg' x y :=
  ⟨h.valid hxy.1, h.valid hxy.2.1, by rw [h.is_eq_eq hwf hxy.1 hxy.2.1]; exact hxy.2.2⟩

theorem EGExt.NodeEQ (hwf: WF eg) {n m: Node} (hnm: NodeEQ eg n m) : NodeEQ eg' n m := by
  cases n <;> cases m <;> simp only [Slotted.NodeEQ] at hnm ⊢
  · exact hnm
  · exact ⟨hnm.1, h.EQ hwf hnm.2⟩
  · exact ⟨hnm.1, hnm.2.imp (fun _ _ e => h.EQ hwf e)⟩

theorem EGExt.HC (hwf: WF eg) {N: Node} {a: AppliedId} (r: HC eg N a) : HC eg' N a := by
  obtain ⟨n, e, s, h1, h2, h3, h3', h4, h5⟩ := r
  exact ⟨n, e, s, h.hc n e h1, h2, h3, h3', h.NodeEQ hwf h4, h.EQ hwf h5⟩

theorem EGExt.HCs (hwf: WF eg) {N: Node} {a: AppliedId} (r: HCs eg N a) : HCs eg' N a := by
  obtain ⟨n, e, s, h1, h2, h3, h3', h3'', h4, h5⟩ := r
  exact ⟨n, e, s, h.hc n e h1, h2, h3, h3', h3'', h.NodeEQ hwf h4, h.EQ hwf h5⟩

theorem EGExt.grows (hwf: WF eg) : Grows eg eg' := ⟨fun _ _ e => h.EQ hwf e, fun _ _ r => h.HCs hwf r⟩

theorem EGExt.canon_eq (hwf: WF eg) {n: Node} (hn: NodeValid eg n) : canon_node eg' n = canon_node eg n := by
  cases n with
  | Var s => rfl
  | Bind v x => simp [canon_node, h.find_eq hwf x (hn x (by simp [Node.children]))]
  | App f xs =>
    simp only [canon_node, Node.App.injEq, true_and]
    exact List.map_congr_left (fun x hx => h.find_eq hwf x (hn x (by simpa [Node.children] using hx)))

theorem EGExt.applied_id_variants_eq {x: AppliedId} (hx: Valid eg x) :
    eg'.uf.applied_id_variants x = eg.uf.applied_id_variants x := by
  have : eg'.uf.classes[x.id]! = eg.uf.classes[x.id]! := h.cls_eq hx.1
  simp only [UnionFind.applied_id_variants, this]

theorem EGExt.node_variants_eq {n: Node} (hn: NodeValid eg n) : node_variants eg'.uf n = node_variants eg.uf n := by
  cases n with
  | Var s => rfl
  | Bind v x => simp only [node_variants, h.applied_id_variants_eq (hn x (by simp [Node.children]))]
  | App f xs =>
    simp only [node_variants]
    congr 1
    have : ∀ x ∈ xs, eg'.uf.applied_id_variants x = eg.uf.applied_id_variants x :=
      fun x hx => h.applied_id_variants_eq (hn x (by simpa [Node.children] using hx))
    clear hn
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, this x List.mem_cons_self, ih (fun y hy => this y (List.mem_cons_of_mem _ hy))]

theorem EGExt.strong_shape_eq {n: Node} (hn: NodeValid eg n) : strong_shape_all eg'.uf n = strong_shape_all eg.uf n := by
  simp only [strong_shape_all, h.node_variants_eq hn]

theorem EGExt.is_leader {i: ℕ} (hi: i < eg.num_classes) (hl: eg.is_leader i) : eg'.is_leader i := by
  simp only [SlottedEGraph.is_leader, h.cls_eq hi]; exact hl

end

/-! ## `add_node` and `add_term` extend the e-graph -/

theorem ext_alloc {shape: Node} (hnone: eg.hashcons[shape]? = none) (free: List Slot) (G: PermGroup) :
    EGExt eg (alloc eg shape free G) := by
  refine ⟨⟨_, rfl⟩, fun n e he => ?_⟩
  rw [alloc_lookup]
  have : shape ≠ n := by rintro rfl; rw [hnone] at he; cases he
  simp [this, he]

theorem ext_add_node (n: Node) : EGExt eg (add_node eg n).1 := by
  rw [add_node_eq]
  split
  · exact EGExt.refl eg
  · rename_i hnone
    exact ext_alloc hnone _ _

mutual
theorem ext_add_term {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) : (t: Term) → EGExt eg (add_term eg t).1
  | .Var _ => ext_add_node _
  | .Bind _ t => (ext_add_term I hwf t).trans (ext_add_node _)
  | .App _ ts => (ext_add_terms I hwf ts).trans (ext_add_node _)

theorem ext_add_terms {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) : (ts: List Term) → EGExt eg (add_terms eg ts).1
  | [] => EGExt.refl eg
  | t :: ts =>
    let A := sound_add_term I hwf t
    (ext_add_term I hwf t).trans (ext_add_terms A.I' A.wf ts)
end

theorem grows_add_term {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) (t: Term) :
    Grows eg (add_term eg t).1 := (ext_add_term I hwf t).grows hwf

-- adding terms doesn't change the equalities of existing e-classes.
theorem is_eq_add_term {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) (t: Term) {x y: AppliedId}
    (hx: Valid eg x) (hy: Valid eg y) : is_eq (add_term eg t).1 x y = is_eq eg x y :=
  (ext_add_term I hwf t).is_eq_eq hwf hx hy

/-! ## `add_term` represents the added term -/

theorem Rep.mono {eg eg': SlottedEGraph} (h: Grows eg eg') : {t: Term} → {a: AppliedId} → Rep eg t a → Rep eg' t a
  | .Var _, _, r => h.hc _ _ r
  | .Bind _ _, _, ⟨c, hc, hn⟩ => ⟨c, Rep.mono h hc, h.hc _ _ hn⟩
  | .App _ ts, _, ⟨cs, hcs, hn⟩ => ⟨cs, RepList.mono h ts cs hcs, h.hc _ _ hn⟩
where
  RepList.mono {eg eg': SlottedEGraph} (h: Grows eg eg') : (ts: List Term) → (cs: List AppliedId) →
      RepList eg ts cs → RepList eg' ts cs
    | [], [], _ => trivial
    | _ :: ts, _ :: cs, ⟨r, rs⟩ => ⟨Rep.mono h r, RepList.mono h ts cs rs⟩
    | [], _ :: _, r => r.elim
    | _ :: _, [], r => r.elim

theorem hc_add_node (I: SoundInv input eg) (hwf: WF eg) (n: Node) (hn: NodeValid eg n) :
    HCs (add_node eg n).1 n (add_node eg n).2 := by
  have R := sound_add_node I hwf n hn
  have hext := ext_add_node (eg := eg) n
  have hCv : NodeValid eg (canon_node eg n) := valid_canon hwf hn
  have hCc := canon_canon_node hwf hn
  have hsl := headD_mem (d := []) (strong_shape_all_ne_nil (mem_node_variants_self hwf hCv))
  obtain ⟨hnd, hlt, hsurj, -⟩ := strong_shape_facts hwf hCv hsl
  obtain ⟨-, -, -, -, hNV⟩ := strong_shape_key hwf hCv hCc hsl
  have hEQ : NodeEQ eg n ((strong_shape_all eg.uf (canon_node eg n)).1.map_slots
      (((strong_shape_all eg.uf (canon_node eg n)).2.headD []).getD · 0)) :=
    (NodeEQ.canon hwf hn).trans hwf (NodeEQ.of_NV hwf hCv hCc hNV)
  -- the hashcons of the result has an entry for the strong shape, whose instance is the result.
  have hlook : ∃ e, (add_node eg n).1.hashcons[(strong_shape_all eg.uf (canon_node eg n)).1]? = some e ∧
      (add_node eg n).2 = rename_dense ((strong_shape_all eg.uf (canon_node eg n)).2.headD []) e := by
    rw [add_node_eq]
    split
    · rename_i x hx; exact ⟨x, hx, rfl⟩
    · exact ⟨_, by rw [alloc_lookup]; simp [SlottedEGraph.num_classes], rfl⟩
  obtain ⟨e, he, hres⟩ := hlook
  have hsub : ∀ s ∈ (strong_shape_all eg.uf (canon_node eg n)).2.headD [], s ∈ n.slots :=
    fun s hs => canon_node_slots_sub hwf hn s (strong_shape_slots_sub hwf hCv hsl s hs)
  refine ⟨_, e, _, he, hnd, hlt, hsurj, hsub, hext.NodeEQ hwf hEQ, ?_⟩
  rw [← hres]
  exact EQ.refl R.wf R.valid

mutual
theorem rep_add_term' {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) : (t: Term) → Rep (add_term eg t).1 t (add_term eg t).2
  | .Var v => hc_add_node I hwf (.Var v) (by simp [NodeValid, Node.children])
  | .Bind v t =>
    let A := sound_add_term I hwf t
    ⟨(add_term eg t).2, (rep_add_term' I hwf t).mono ((ext_add_node _).grows A.wf),
      hc_add_node A.I' A.wf _ (by simpa [NodeValid, Node.children] using A.valid)⟩
  | .App f ts =>
    let A := sound_add_terms I hwf ts
    ⟨(add_terms eg ts).2, RepList_mono' ((ext_add_node _).grows A.wf) (rep_add_terms' I hwf ts),
      hc_add_node A.I' A.wf _ A.valid⟩

theorem rep_add_terms' {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) : (ts: List Term) → RepList (add_terms eg ts).1 ts (add_terms eg ts).2
  | [] => trivial
  | t :: ts =>
    let A := sound_add_term I hwf t
    ⟨(rep_add_term' I hwf t).mono ((ext_add_terms A.I' A.wf ts).grows A.wf), rep_add_terms' A.I' A.wf ts⟩

theorem RepList_mono' {eg eg': SlottedEGraph} (h: Grows eg eg') {ts: List Term} {cs: List AppliedId}
    (r: RepList eg ts cs) : RepList eg' ts cs := Rep.mono.RepList.mono h ts cs r
end

theorem rep_add_term {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) (t: Term) :
    Rep (add_term eg t).1 t (add_term eg t).2 := rep_add_term' I hwf t

/-! ## `add_term` commutes with renaming -/

theorem idxOf_map_inj {f: Slot → Slot} (hf: Function.Injective f) (a: Slot) :
    (l: List Slot) → (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    simp only [List.map_cons, List.idxOf_cons, idxOf_map_inj hf a l]
    by_cases h : b = a
    · subst h; simp
    · have : f b ≠ f a := fun e => h (hf e)
      simp [h, this]

theorem perm_between_map_inj {f: Slot → Slot} (hf: Function.Injective f) (n: ℕ) (x y: AppliedId) :
    perm_between n (x.map_slots f) (y.map_slots f) = perm_between n x y := by
  have hc : ∀ a, ((y.args.map f).contains (f a)) = y.args.contains a := by
    intro a
    rw [Bool.eq_iff_iff]; simp [hf.eq_iff]
  simp only [perm_between, AppliedId.map_slots, List.length_map, List.all_map, Function.comp_def, hc, List.map_map,
    idxOf_map_inj hf]

theorem canon_node_map (hwf: WF eg) (f: Slot → Slot) {n: Node} (hn: NodeValid eg n) :
    canon_node eg (n.map_slots f) = (canon_node eg n).map_slots f := by
  cases n with
  | Var s => rfl
  | Bind v x => simp [canon_node, Node.map_slots, find_map_slots hwf f x (hn x (by simp [Node.children]))]
  | App g xs =>
    simp only [canon_node, Node.map_slots, List.map_map, Node.App.injEq, true_and]
    exact List.map_congr_left (fun x hx => find_map_slots hwf f x (hn x (by simpa [Node.children] using hx)))

theorem headD_map_nil {g: List Slot → List Slot} (hg: g [] = []) (l: List (List Slot)) :
    (l.map g).headD [] = g (l.headD []) := by
  cases l <;> simp [hg]

theorem new_group_map {f: Slot → Slot} (hf: Function.Injective f) {sl: List Slot} {all: List (List Slot)}
    {free: List Slot} (hfree: ∀ j ∈ free, j < sl.length) (hlen: ∀ sl' ∈ all, sl'.length = sl.length) :
    new_group (sl.map f) (all.map (·.map f)) free = new_group sl all free := by
  have step : ∀ sl' ∈ all, ∀ g, new_group_step (sl.map f) free g (sl'.map f) = new_group_step sl free g sl' := by
    intro sl' hsl' g
    have h0 : ∀ j ∈ (⟨0, free⟩: AppliedId).args, j < sl.length := hfree
    have h1 : ∀ j ∈ (⟨0, free⟩: AppliedId).args, j < sl'.length := fun j hj => (hlen sl' hsl') ▸ hfree j hj
    simp only [new_group_step, ← rename_dense_map f h0, ← rename_dense_map f h1, perm_between_map_inj hf]
  unfold new_group
  rw [List.foldl_map]
  generalize PermGroup_trivial free.length = init
  induction all generalizing init with
  | nil => rfl
  | cons sl' all ih =>
    simp only [List.foldl_cons, step sl' List.mem_cons_self]
    exact ih (fun s h => hlen s (List.mem_cons_of_mem _ h)) (fun s h g => step s (List.mem_cons_of_mem _ h) g) _

theorem add_node_rename (hwf: WF eg) (m: Renaming) {n: Node} (hn: NodeValid eg n) :
    add_node eg (n.map_slots m) = ((add_node eg n).1, (add_node eg n).2.map_slots m) := by
  have hCv : NodeValid eg (canon_node eg n) := valid_canon hwf hn
  have hss := strong_shape_map hwf hCv (f := m) (fun a b _ _ h => m.injective h)
  have hsl := headD_mem (d := []) (strong_shape_all_ne_nil (mem_node_variants_self hwf hCv))
  obtain ⟨hnd, hlt, -, -⟩ := strong_shape_facts hwf hCv hsl
  rw [add_node_eq, add_node_eq, canon_node_map hwf m hn, hss]
  simp only [headD_map_nil (g := (·.map m)) rfl]
  split
  · rename_i x hx
    simp only
    rw [rename_dense_map m (fun j hj => hlt j (hwf.hashcons_slots _ x hx j hj))]
  · have hfree : new_free (strong_shape_all eg.uf (canon_node eg n)).1
        (((strong_shape_all eg.uf (canon_node eg n)).2.headD []).map m) =
        new_free (strong_shape_all eg.uf (canon_node eg n)).1 ((strong_shape_all eg.uf (canon_node eg n)).2.headD []) := by
      simp [new_free]
    have hfree_lt : ∀ j ∈ new_free (strong_shape_all eg.uf (canon_node eg n)).1
        ((strong_shape_all eg.uf (canon_node eg n)).2.headD []), j < ((strong_shape_all eg.uf (canon_node eg n)).2.headD []).length := by
      intro j hj; simp only [new_free, List.mem_filter, List.mem_range] at hj; exact hj.1
    simp only [hfree]
    rw [new_group_map m.injective hfree_lt (fun sl' h => strong_shape_length_eq h hsl)]
    simp only [Prod.mk.injEq, true_and]
    rw [rename_dense_map m hfree_lt]

mutual
theorem add_term_rename' {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) (m: Renaming) : (t: Term) →
    add_term eg (rename m t) = ((add_term eg t).1, (add_term eg t).2.map_slots m)
  | .Var v => by
    rw [rename_var, add_term_var, add_term_var]
    exact add_node_rename hwf m (n := .Var v) (by simp [NodeValid, Node.children])
  | .Bind v t => by
    let A := sound_add_term I hwf t
    rw [rename_bind, add_term_bind, add_term_bind, add_term_rename' I hwf m t]
    exact add_node_rename A.wf m (n := .Bind v (add_term eg t).2) (by simpa [NodeValid, Node.children] using A.valid)
  | .App f ts => by
    let A := sound_add_terms I hwf ts
    rw [rename_app, add_term_app, add_term_app, add_terms_rename' I hwf m ts]
    exact add_node_rename A.wf m (n := .App f (add_terms eg ts).2) A.valid

theorem add_terms_rename' {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) (m: Renaming) : (ts: List Term) →
    add_terms eg (ts.map (rename m ·)) = ((add_terms eg ts).1, (add_terms eg ts).2.map (·.map_slots m))
  | [] => rfl
  | t :: ts => by
    let A := sound_add_term I hwf t
    rw [List.map_cons, add_terms_cons, add_terms_cons, add_term_rename' I hwf m t]
    simp only
    rw [add_terms_rename' A.I' A.wf m ts]
    rfl
end

-- `add_term` commutes with renaming.
theorem add_term_rename {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) (m: Renaming) (t: Term) :
    add_term eg (rename m t) = ((add_term eg t).1, (add_term eg t).2.map_slots m) := add_term_rename' I hwf m t

end Slotted
