module

public import SlottedLean.Completeness.Shape

@[expose] public section

/-! In a closed e-graph, every e-node has a unique e-class (`HC.func`),
and adding a represented term doesn't change the e-graph and finds its e-class (`add_term_of_rep`). -/

namespace Slotted

variable {eg: SlottedEGraph}

theorem add_term_var (eg: SlottedEGraph) (v: Slot) : add_term eg (Term.Var v) = add_node eg (Node.Var v) := rfl
theorem add_term_bind (eg: SlottedEGraph) (v: Slot) (t: Term) :
    add_term eg (Term.Bind v t) = add_node (add_term eg t).1 (Node.Bind v (add_term eg t).2) := rfl
theorem add_term_app (eg: SlottedEGraph) (f: String) (ts: List Term) :
    add_term eg (Term.App f ts) = add_node (add_terms eg ts).1 (Node.App f (add_terms eg ts).2) := rfl
theorem add_terms_nil (eg: SlottedEGraph) : add_terms eg [] = (eg, []) := rfl
theorem add_terms_cons (eg: SlottedEGraph) (t: Term) (ts: List Term) :
    add_terms eg (t :: ts) =
      ((add_terms (add_term eg t).1 ts).1, (add_term eg t).2 :: (add_terms (add_term eg t).1 ts).2) := rfl

theorem HC.congr (hwf: WF eg) {N N': Node} {a: AppliedId} (h: NodeEQ eg N N') (r: HC eg N a) : HC eg N' a := by
  obtain ⟨n, e, s, h1, h2, h3, h3', h4, h5⟩ := r
  exact ⟨n, e, s, h1, h2, h3, h3', (h.symm hwf).trans hwf h4, h5⟩

theorem HC.eq (hwf: WF eg) {N: Node} {a a': AppliedId} (r: HC eg N a) (h: EQ eg a a') : HC eg N a' := by
  obtain ⟨n, e, s, h1, h2, h3, h3', h4, h5⟩ := r
  exact ⟨n, e, s, h1, h2, h3, h3', h4, (h.symm hwf).trans hwf h5⟩

theorem HCs.hc {N: Node} {a: AppliedId} (r: HCs eg N a) : HC eg N a := by
  obtain ⟨n, e, s, h1, h2, h3, h3', -, h4, h5⟩ := r
  exact ⟨n, e, s, h1, h2, h3, h3', h4, h5⟩

theorem HCs.eq (hwf: WF eg) {N: Node} {a a': AppliedId} (r: HCs eg N a) (h: EQ eg a a') : HCs eg N a' := by
  obtain ⟨n, e, s, h1, h2, h3, h3', h3'', h4, h5⟩ := r
  exact ⟨n, e, s, h1, h2, h3, h3', h3'', h4, (h.symm hwf).trans hwf h5⟩

/-! ## Helpers -/

theorem length_eq_of_slots {n: Node} {a b: ℕ} (ha: ∀ i ∈ n.slots, i < a) (ha': ∀ i < a, i ∈ n.slots)
    (hb: ∀ i ∈ n.slots, i < b) (hb': ∀ i < b, i ∈ n.slots) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd (ha a (hb' a h)) (Nat.lt_irrefl a)
  · exact h
  · exact absurd (hb b (ha' b h)) (Nat.lt_irrefl b)

theorem rename_dense_map (f: Slot → Slot) {t: List Slot} {x: AppliedId} (h: ∀ j ∈ x.args, j < t.length) :
    (rename_dense t x).map_slots f = rename_dense (t.map f) x := by
  simp only [rename_dense, AppliedId.map_slots, List.map_map, AppliedId.mk.injEq, true_and]
  apply List.map_congr_left
  intro j hj
  simp [List.getElem?_eq_getElem (h j hj)]

theorem range_map_getD' {s: List Slot} : (List.range s.length).map (s.getD · 0) = s := range_map_getD rfl

-- The slots of a slot list achieving the strong shape are slots of the e-node.
theorem strong_shape_slots_sub (hwf: WF eg) {M: Node} (hM: NodeValid eg M) {t: List Slot}
    (ht: t ∈ (strong_shape_all eg.uf M).2) : ∀ j ∈ t, j ∈ M.slots := by
  obtain ⟨v, hv, hw⟩ := mem_strong_shape_all ht
  obtain ⟨-, -, hspec⟩ := weak_shape_spec v
  have hsurj := weak_shape_surj v
  rw [hw] at hspec hsurj
  intro j hj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  have hi' := hsurj i hi
  have : t[i] ∈ v.slots := by
    rw [← hspec, slots_map_slots]
    exact List.mem_map.mpr ⟨i, hi', by simp [List.getElem?_eq_getElem hi]⟩
  exact NV.slots_sub hwf hM (mem_node_variants_iff.mp hv) _ this

-- Renaming the args of `rename_dense t x` injectively keeps them distinct.
theorem rename_dense_nodup_map {s t: List Slot} {x: AppliedId} (hs: s.Nodup) (hx: (rename_dense t x).args.Nodup)
    (hxt: ∀ j ∈ x.args, j < t.length) (ht: ∀ j ∈ t, j < s.length) :
    ((rename_dense t x).args.map (s.getD · 0)).Nodup := by
  apply List.Nodup.map_on _ hx
  intro a ha b hb h
  have hlt : ∀ c ∈ (rename_dense t x).args, c < s.length := by
    intro c hc
    simp only [rename_dense, List.mem_map] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    exact ht _ (by simp [List.getElem?_eq_getElem (hxt j hj), List.getElem_mem])
  exact getD_inj_lt hs a b (hlt a ha) (hlt b hb) h

/-! ## Keys of closed e-graphs -/

theorem key_facts (hC: Closed eg) {n: Node} {e: AppliedId} (he: eg.hashcons[n]? = some e) :
    NodeValid eg n ∧ NodeCanon eg n ∧ (strong_shape_all eg.uf n).1 = n ∧
    ∃ k, List.range k ∈ (strong_shape_all eg.uf n).2 ∧ (∀ i ∈ n.slots, i < k) ∧ (∀ i < k, i ∈ n.slots) := by
  have hwf := hC.wf
  have hv : NodeValid eg n := (hwf.hashcons_valid n e he).2
  have hCv : NodeValid eg (canon_node eg n) := valid_canon hwf hv
  have hCc := canon_canon_node hwf hv
  have hsl := headD_mem (d := []) (strong_shape_all_ne_nil (mem_node_variants_self hwf hCv))
  obtain ⟨h1, h2, h3, h4, -⟩ := strong_shape_key hwf hCv hCc hsl
  obtain ⟨-, h5, h6, -⟩ := strong_shape_facts hwf hCv hsl
  have hk := hC.key n e he
  rw [hk] at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, _, h4, h5, h6⟩

-- A renamed key has the key as strong shape, and the renamed slot lists of the key.
theorem key_rename (hC: Closed eg) {n: Node} {e: AppliedId} (he: eg.hashcons[n]? = some e) {s: List Slot}
    (hs: s.Nodup) (hlt: ∀ i ∈ n.slots, i < s.length) :
    strong_shape_all eg.uf (n.map_slots (s.getD · 0)) = (n, (strong_shape_all eg.uf n).2.map (·.map (s.getD · 0))) := by
  obtain ⟨hv, -, hfix, -⟩ := key_facts hC he
  rw [strong_shape_map hC.wf hv (fun a b ha hb => getD_inj_lt hs a b (hlt a ha) (hlt b hb)), hfix]

/-! ## `HC` is functional in closed e-graphs -/

theorem HC.func (hC: Closed eg) {N: Node} {a b: AppliedId} (ha: HC eg N a) (hb: HC eg N b) : EQ eg a b := by
  have hwf := hC.wf
  obtain ⟨n, e, s, he, hs, hlt, hsurj, hN, hae⟩ := ha
  obtain ⟨n', e', s', he', hs', hlt', hsurj', hN', hbe⟩ := hb
  obtain ⟨hv, hc, -, k, hk, hk1, hk2⟩ := key_facts hC he
  obtain ⟨hv', hc', -, -⟩ := key_facts hC he'
  -- the two instances are variants of each other.
  have hMM : NodeEQ eg (n.map_slots (s.getD · 0)) (n'.map_slots (s'.getD · 0)) := (hN.symm hwf).trans hwf hN'
  have hNV := NV.of_NodeEQ hwf (hc.map_slots _) (hc'.map_slots _) hMM
  have hss := hNV.strong_shape hwf hMM.valid_left
  rw [key_rename hC he hs hlt, key_rename hC he' hs' hlt'] at hss
  obtain ⟨hnn, hsets⟩ := hss
  simp only at hnn hsets
  rw [hnn] at hsets he' hlt' hsurj'
  rw [he] at he'
  cases he'
  -- `s'` is a renamed slot list of the key.
  have hlen' : s'.length = k := length_eq_of_slots hlt' hsurj' hk1 hk2
  have hlen : s.length = k := length_eq_of_slots hlt hsurj hk1 hk2
  have hs'mem : s' ∈ (strong_shape_all eg.uf n).2.map (·.map (s.getD · 0)) := by
    apply (hsets s').mp
    exact List.mem_map.mpr ⟨_, hk, by rw [← hlen']; exact range_map_getD'⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs'mem
  -- apply the symmetry `t ~ id` of the key, renamed by `s`.
  have hsym := hC.sym n e he t ht _ hk
  have hevalid := (hwf.hashcons_valid n e he).1
  have heargs : ∀ j ∈ e.args, j < k := fun j hj => hk1 j (hwf.hashcons_slots n e he j hj)
  have htlen : t.length = k := by
    rw [strong_shape_length_eq ht hk]; simp
  have ht_lt : ∀ j ∈ t, j < s.length := fun j hj => hlen ▸ hk1 j (strong_shape_slots_sub hwf hv ht j hj)
  have hr_lt : ∀ j ∈ List.range k, j < s.length := fun j hj => hlen ▸ List.mem_range.mp hj
  have hmap := hsym.map_slots' hwf (s.getD · 0)
    (rename_dense_nodup_map hs hsym.1.2.1 (htlen ▸ heargs) ht_lt)
    (rename_dense_nodup_map hs hsym.2.1.2.1 (by simpa using heargs) hr_lt)
  rw [rename_dense_map _ (htlen ▸ heargs), rename_dense_map _ (by simpa using heargs),
    show (List.range k).map (s.getD · 0) = s by rw [← hlen]; exact range_map_getD'] at hmap
  exact (hae.trans hwf (hmap.symm hwf)).trans hwf (hbe.symm hwf)

/-! ## Adding represented e-nodes and terms -/

theorem bound_slots_map (f: Slot → Slot) (n: Node) : (n.map_slots f).bound_slots = n.bound_slots.map f := by
  cases n <;> simp [Node.map_slots, Node.bound_slots]

theorem bound_slots_sub (n: Node) : ∀ s ∈ n.bound_slots, s ∈ n.slots := by
  cases n <;> simp [Node.bound_slots, Node.slots]

theorem canon_node_bound (n: Node) : (canon_node eg n).bound_slots = n.bound_slots := by
  cases n <;> simp [canon_node, Node.bound_slots]

theorem canon_node_slots_sub (hwf: WF eg) {n: Node} (hn: NodeValid eg n) : ∀ s ∈ (canon_node eg n).slots, s ∈ n.slots := by
  cases n with
  | Var v => simp [canon_node]
  | Bind v x =>
    simp only [canon_node, Node.slots, List.mem_cons]
    rintro s (rfl | hs)
    · exact Or.inl rfl
    · exact Or.inr (find_args_sub hwf x (hn x (by simp [Node.children])) s hs)
  | App f xs =>
    simp only [canon_node, Node.slots, List.mem_flatMap, List.mem_map]
    rintro s ⟨_, ⟨x, hx, rfl⟩, hs⟩
    exact ⟨x, hx, find_args_sub hwf x (hn x (by simpa [Node.children] using hx)) s hs⟩

-- In a closed e-graph, adding an e-node which is already represented finds its e-class.
theorem add_node_of_hc (hC: Closed eg) {N: Node} (hN: NodeValid eg N) {a: AppliedId} (h: HC eg N a) :
    (add_node eg N).1 = eg ∧ EQ eg (add_node eg N).2 a ∧
    ∀ s ∈ (add_node eg N).2.args, s ∈ N.slots ∧ s ∉ N.bound_slots := by
  have hwf := hC.wf
  have hCv : NodeValid eg (canon_node eg N) := valid_canon hwf hN
  have hCc := canon_canon_node hwf hN
  have hCa : HC eg (canon_node eg N) a := HC.congr hwf (NodeEQ.canon hwf hN) h
  obtain ⟨n, e, s, he, hs, hlt, hsurj, hCn, hae⟩ := hCa
  obtain ⟨hv, hc, -, -⟩ := key_facts hC he
  have hNV := NV.of_NodeEQ hwf hCc (hc.map_slots _) hCn
  have hsh : (strong_shape_all eg.uf (canon_node eg N)).1 = n := by
    rw [← (hNV.strong_shape hwf hCv).1, key_rename hC he hs hlt]
  have hsl := headD_mem (d := []) (strong_shape_all_ne_nil (mem_node_variants_self hwf hCv))
  set sl := (strong_shape_all eg.uf (canon_node eg N)).2.headD []
  have hadd : add_node eg N = (eg, rename_dense sl e) := by
    rw [add_node_eq]; simp only [hsh, he]; rfl
  rw [hadd]
  obtain ⟨hnd, hlt', hsurj', -⟩ := strong_shape_facts hwf hCv hsl
  obtain ⟨-, -, -, -, hNVsl⟩ := strong_shape_key hwf hCv hCc hsl
  rw [hsh] at hlt' hsurj' hNVsl
  have hev := (hwf.hashcons_valid n e he).1
  have heargs : ∀ j ∈ e.args, j < sl.length := fun j hj => hlt' j (hwf.hashcons_slots n e he j hj)
  have hvalid : Valid eg (rename_dense sl e) := valid_rename_dense hev hnd heargs
  have hb : HC eg (canon_node eg N) (rename_dense sl e) :=
    ⟨n, e, sl, he, hnd, hlt', hsurj', NodeEQ.of_NV hwf hCv hCc hNVsl, EQ.refl hwf hvalid⟩
  refine ⟨rfl, HC.func hC hb ⟨n, e, s, he, hs, hlt, hsurj, hCn, hae⟩, ?_⟩
  -- the args are slots of the variant `n.map sl` of `canon N`, which are not bound.
  intro x hx
  simp only [rename_dense, List.mem_map] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  have hjn := hwf.hashcons_slots n e he j hj
  have hjb := hC.bound n e he j hj
  have h1 : sl.getD j 0 ∈ (n.map_slots (sl.getD · 0)).slots := by
    rw [slots_map_slots]; exact List.mem_map_of_mem hjn
  have h2 : sl.getD j 0 ∉ (n.map_slots (sl.getD · 0)).bound_slots := by
    rw [bound_slots_map]
    intro hb
    obtain ⟨b, hb, he'⟩ := List.mem_map.mp hb
    have := getD_inj_lt hnd b j (hlt' b (bound_slots_sub n b hb)) (heargs j hj) he'
    exact hjb (this ▸ hb)
  refine ⟨canon_node_slots_sub hwf hN _ (NV.slots_sub hwf hCv hNVsl _ h1), ?_⟩
  rw [← canon_node_bound (eg := eg), ← hNVsl.bound_slots]
  exact h2

mutual
theorem add_term_of_rep' (hC: Closed eg) : (t: Term) → (a: AppliedId) → Rep eg t a →
    (add_term eg t).1 = eg ∧ EQ eg (add_term eg t).2 a ∧ ∀ s ∈ (add_term eg t).2.args, s ∈ free_slots t
  | .Var v, a, r => by
    obtain ⟨h1, h2, h3⟩ := add_node_of_hc hC (N := .Var v) (by simp [NodeValid, Node.children]) r.hc
    refine ⟨h1, h2, fun s hs => ?_⟩
    have := (h3 s hs).1
    simpa [Node.slots, free_slots] using this
  | .Bind v t, a, r => by
    obtain ⟨c, hc, hn⟩ := r
    obtain ⟨h1, h2, h3⟩ := add_term_of_rep' hC t c hc
    rw [add_term_bind, h1]
    have hN : NodeValid eg (.Bind v (add_term eg t).2) := by simp [NodeValid, Node.children, h2.1]
    have hn' : HC eg (.Bind v (add_term eg t).2) a := HC.congr hC.wf (N := .Bind v c) (show NodeEQ eg (.Bind v c) (.Bind v (add_term eg t).2) from ⟨rfl, h2.symm hC.wf⟩) hn.hc
    obtain ⟨k1, k2, k3⟩ := add_node_of_hc hC hN hn'
    refine ⟨k1, k2, fun s hs => ?_⟩
    obtain ⟨hs1, hs2⟩ := k3 s hs
    simp only [Node.slots, Node.bound_slots, List.mem_cons, List.not_mem_nil, or_false] at hs1 hs2
    rcases hs1 with rfl | hs1
    · exact absurd rfl hs2
    · simp only [free_slots, List.mem_filter, decide_eq_true_eq]
      exact ⟨h3 s hs1, hs2⟩
  | .App f ts, a, r => by
    obtain ⟨cs, hcs, hn⟩ := r
    obtain ⟨h1, h2, h3⟩ := add_terms_of_rep' hC ts cs hcs
    rw [add_term_app, h1]
    have hN : NodeValid eg (.App f (add_terms eg ts).2) := by
      intro c hc
      obtain ⟨c', -, h⟩ := forall₂_mem_left h2 (by simpa [Node.children] using hc)
      exact h.1
    have hn' : HC eg (.App f (add_terms eg ts).2) a :=
      HC.congr hC.wf (N := .App f cs) (show NodeEQ eg (.App f cs) (.App f (add_terms eg ts).2) from
        ⟨rfl, forall₂_symm' (fun _ _ _ h => h.symm hC.wf) h2⟩) hn.hc
    obtain ⟨k1, k2, k3⟩ := add_node_of_hc hC hN hn'
    refine ⟨k1, k2, fun s hs => ?_⟩
    have hs1 := (k3 s hs).1
    simp only [Node.slots, List.mem_flatMap] at hs1
    obtain ⟨c, hc, hsc⟩ := hs1
    obtain ⟨t, ht, hst⟩ := h3 c hc s hsc
    simp only [free_slots, List.mem_flatMap]
    exact ⟨⟨t, ht⟩, List.mem_attach _ _, hst⟩

theorem add_terms_of_rep' (hC: Closed eg) : (ts: List Term) → (cs: List AppliedId) → RepList eg ts cs →
    (add_terms eg ts).1 = eg ∧ List.Forall₂ (EQ eg) (add_terms eg ts).2 cs ∧
    ∀ c ∈ (add_terms eg ts).2, ∀ s ∈ c.args, ∃ t ∈ ts, s ∈ free_slots t
  | [], [], _ => ⟨rfl, List.Forall₂.nil, by simp [add_terms_nil]⟩
  | t :: ts, c :: cs, ⟨h, hs⟩ => by
    obtain ⟨h1, h2, h3⟩ := add_term_of_rep' hC t c h
    obtain ⟨k1, k2, k3⟩ := add_terms_of_rep' hC ts cs hs
    rw [add_terms_cons, h1]
    refine ⟨k1, List.Forall₂.cons h2 k2, ?_⟩
    intro c' hc' s hs'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact ⟨t, List.mem_cons_self, h3 s hs'⟩
    · obtain ⟨t', ht', h⟩ := k3 c' hc' s hs'
      exact ⟨t', List.mem_cons_of_mem _ ht', h⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

-- In a closed e-graph, adding a represented term finds its e-class.
theorem add_term_of_rep (hC: Closed eg) {t: Term} {a: AppliedId} (r: Rep eg t a) :
    (add_term eg t).1 = eg ∧ EQ eg (add_term eg t).2 a :=
  ⟨(add_term_of_rep' hC t a r).1, (add_term_of_rep' hC t a r).2.1⟩

-- the e-class of a term only uses its free slots.
theorem add_term_args (hC: Closed eg) {t: Term} {a: AppliedId} (r: Rep eg t a) :
    ∀ s ∈ (add_term eg t).2.args, s ∈ free_slots t :=
  (add_term_of_rep' hC t a r).2.2

end Slotted
