module

public import SlottedLean.Completeness.Embed

@[expose] public section

/-! Completeness of `rebuild_hashcons`: the old hashcons entries are represented in the new hashcons
(modulo the returned future unions), and if no e-class was shrunk, the new hashcons is closed
(modulo the returned future unions). -/

namespace Slotted

variable {input: Input} {eg: SlottedEGraph}

/-! ## Helpers -/

theorem EQ.congr_uf {G G': SlottedEGraph} (h: G.uf = G'.uf) {x y: AppliedId} (e: EQ G x y) : EQ G' x y := by
  obtain ⟨uf, hc⟩ := G
  obtain ⟨uf', hc'⟩ := G'
  simp only at h
  subst h
  exact e

theorem Refines.congr_uf {G G': SlottedEGraph} (h: G.uf = G'.uf) : Refines G G' := fun _ _ e => e.congr_uf h

-- Well-formedness only depends on the union-find, and on the hashcons entries.
theorem wf_sub {G G': SlottedEGraph} (hwf: WF G') (huf: G.uf = G'.uf)
    (hsub: ∀ (k: Node) (e: AppliedId), G.hashcons[k]? = some e → G'.hashcons[k]? = some e) : WF G := by
  obtain ⟨uf, hc⟩ := G
  obtain ⟨uf', hc'⟩ := G'
  simp only at huf
  subst huf
  exact { hwf with
    hashcons_valid := fun n x h => hwf.hashcons_valid n x (hsub n x h)
    hashcons_slots := fun n x h => hwf.hashcons_slots n x (hsub n x h) }

theorem cmpl_rh_shrink {Gc G': SlottedEGraph} (hwf: WF Gc) {x0: AppliedId} (hx0: Valid Gc x0) {keep: List Slot}
    {sh: Bool} (huf: G'.uf = (rh_shrink Gc.uf x0 keep sh).1) (hwf': WF G')
    (hsub: ∀ (k: Node) (e: AppliedId), Gc.hashcons[k]? = some e → G'.hashcons[k]? = some e) :
    Refines Gc G' ∧ EQ G' x0 (rh_shrink Gc.uf x0 keep sh).2.1 ∧
    (∀ s ∈ (rh_shrink Gc.uf x0 keep sh).2.1.args, s ∈ keep) ∧
    ((rh_shrink Gc.uf x0 keep sh).2.2 = false → sh = false ∧ G'.uf = Gc.uf) := by
  unfold rh_shrink at huf ⊢
  cases hs : Gc.uf.shrink x0 keep with
  | some r =>
    obtain ⟨uf', x'⟩ := r
    simp only [hs] at huf ⊢
    have hwf'' : WF { Gc with uf := uf' } := wf_sub hwf' huf.symm hsub
    obtain ⟨h1, h2⟩ := cmpl_shrink hwf hx0 hs hwf''
    exact ⟨h1.trans (Refines.congr_uf huf.symm), h2.congr_uf huf.symm, shrink_args_sub hwf hx0 hs,
      fun h => absurd h (by simp)⟩
  | none =>
    simp only [hs] at huf ⊢
    exact ⟨Refines.congr_uf huf.symm, (EQ.find hwf hx0).congr_uf huf.symm, shrink_none_sub hs,
      fun h => ⟨h, huf⟩⟩

/-! ## The fold invariant -/

structure CInv (eg: SlottedEGraph) (st: RHState) (done: List (Node × AppliedId)) : Prop where
  ref : Refines eg (gr st)
  kd : KeysDense (gr st)
  -- the processed entries are represented, in every e-graph knowing the new entries and future unions.
  emb : ∀ F: SlottedEGraph, WF F → Refines (gr st) F → EmbedAll (gr st) F → (∀ p ∈ st.2.2.1, EQ F p.1 p.2) →
    ∀ e ∈ done, HCs F e.1 e.2
  -- without shrinking, the new hashcons is closed (modulo the future unions).
  cl : st.2.2.2 = false → st.1 = eg.uf ∧ ∀ (k: Node) (v: AppliedId), st.2.1[k]? = some v →
    (strong_shape_all eg.uf (canon_node eg k)).1 = k ∧ (∀ s ∈ v.args, s ∉ k.bound_slots) ∧
    ∀ G: SlottedEGraph, WF G → Refines (gr st) G → (∀ p ∈ st.2.2.1, EQ G p.1 p.2) →
      ∀ t ∈ (strong_shape_all eg.uf k).2, ∀ t' ∈ (strong_shape_all eg.uf k).2,
        EQ G (rename_dense t v) (rename_dense t' v)

theorem cinv_init (eg: SlottedEGraph) : CInv eg (eg.uf, ∅, [], false) [] where
  ref := Refines.congr_uf rfl
  kd := by intro k e h; simp [gr] at h
  emb := by simp
  cl := fun _ => ⟨rfl, by intro k v h; simp at h⟩

theorem rename_dense_idxOf {slots: List Slot} (_hnd: slots.Nodup) {x1: AppliedId} (h: ∀ s ∈ x1.args, s ∈ slots) :
    rename_dense slots ⟨x1.id, x1.args.map (slots.idxOf ·)⟩ = x1 := by
  simp only [rename_dense, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id x1.args]
  apply List.map_congr_left
  intro s hs
  have := List.idxOf_lt_length_iff.mpr (h s hs)
  simp [List.getElem?_eq_getElem this, List.getElem_idxOf]

theorem cinv_step (I: SoundInv input eg) (hwf: WF eg) {st: RHState} (Inv: RHInv I st)
    {done: List (Node × AppliedId)} (C: CInv eg st done) (n: Node) (x0: AppliedId)
    (h: eg.hashcons[n]? = some x0) : CInv eg (rh_step eg st n x0) (done ++ [(n, x0)]) := by
  have Inv' := rh_step_sound I hwf Inv n x0 h
  have hwfc : WF (gr st) := Inv.wf
  have hn0 := hwf.hashcons_valid n x0 h
  have hn : NodeValid (gr st) n := fun c hc => Inv.mono c (hn0.2 c hc)
  have hx0 : Valid (gr st) x0 := Inv.mono x0 hn0.1
  set nc := canon_node { uf := st.1, hashcons := eg.hashcons } n with hnc_def
  have hnc_eq : nc = canon_node (gr st) n := canon_node_uf rfl n
  have hncv : NodeValid (gr st) nc := by rw [hnc_eq]; exact valid_canon hwfc hn
  have hncc : NodeCanon (gr st) nc := by rw [hnc_eq]; exact canon_canon_node hwfc hn
  set sh := (strong_shape_all st.1 nc).1 with hsh_def
  set all := (strong_shape_all st.1 nc).2 with hall_def
  set slots := all.headD [] with hslots_def
  have hslots : slots ∈ all := headD_mem (strong_shape_all_ne_nil (mem_node_variants_self hwfc hncv))
  obtain ⟨hnd, hlt, hsurj, hshv⟩ := strong_shape_facts hwfc hncv hslots
  obtain ⟨-, hshc, hfix, hrange, hNV⟩ := strong_shape_key hwfc hncv hncc hslots
  have hlt : ∀ s ∈ sh.slots, s < slots.length := hlt
  have hsurj : ∀ i < slots.length, i ∈ sh.slots := hsurj
  have hshv : NodeValid (gr st) sh := hshv
  have hshc : NodeCanon (gr st) sh := hshc
  have hfix : (strong_shape_all st.1 sh).1 = sh := hfix
  have hrange : List.range slots.length ∈ (strong_shape_all st.1 sh).2 := hrange
  have hNV : NV (gr st) nc (sh.map_slots (slots.getD · 0)) := hNV
  set keep := slots.filter (· ∉ n.bound_slots) with hkeep_def
  set r := rh_shrink st.1 x0 keep st.2.2.2 with hr_def
  set x1 := r.2.1 with hx1_def
  set x' : AppliedId := ⟨x1.id, x1.args.map (slots.idxOf ·)⟩ with hx'_def
  set newfu := all.map (fun sl' => (rename_dense slots x', rename_dense sl' x')) with hnewfu_def
  -- facts about the variant of `n` achieving the strong shape.
  have hNE : NodeEQ (gr st) n (sh.map_slots (slots.getD · 0)) :=
    (hnc_eq ▸ NodeEQ.canon hwfc hn).trans hwfc (NodeEQ.of_NV hwfc hncv hncc hNV)
  have hslots_sub : ∀ s ∈ slots, s ∈ n.slots := fun s hs =>
    canon_node_slots_sub hwfc hn s (hnc_eq ▸ strong_shape_slots_sub hwfc hncv hslots s hs)
  have hinj : ∀ a ∈ sh.slots, ∀ b ∈ sh.slots, slots.getD a 0 = slots.getD b 0 → a = b :=
    fun a ha b hb e => getD_inj_lt hnd a b (hlt a ha) (hlt b hb) e
  -- the shape of the next state.
  have hcases : (∃ y, st.2.1[sh]? = some y ∧
      rh_step eg st n x0 = (r.1, st.2.1, (x', y) :: (newfu ++ st.2.2.1), r.2.2)) ∨
      (st.2.1[sh]? = none ∧ rh_step eg st n x0 = (r.1, st.2.1.insert sh x', newfu ++ st.2.2.1, r.2.2)) := by
    cases hlook : st.2.1[sh]? with
    | some y =>
      refine Or.inl ⟨y, rfl, ?_⟩
      unfold rh_step
      dsimp only
      split
      · rename_i y' hy'
        have : some y' = some y := hy'.symm.trans hlook
        cases this
        rfl
      · rename_i hy'
        have : (none : Option AppliedId) = some y := hy'.symm.trans hlook
        cases this
    | none =>
      refine Or.inr ⟨rfl, ?_⟩
      unfold rh_step
      dsimp only
      split
      · rename_i y' hy'
        have : some y' = none := hy'.symm.trans hlook
        cases this
      · rfl
  -- common facts for both cases: the next state has union-find `r.1`, a hashcons extending `st.2.1`
  -- with an entry `sh ↦ ev` with `x' ~ ev` modulo the new future unions.
  obtain ⟨hc', fu', ev, hstep, hsub, hlook', hfu_old, hfu_new, hxev, hnew⟩ :
      ∃ hc' fu' ev, rh_step eg st n x0 = (r.1, hc', fu', r.2.2) ∧
        (∀ (k: Node) (e: AppliedId), st.2.1[k]? = some e → hc'[k]? = some e) ∧ hc'[sh]? = some ev ∧
        (∀ p ∈ st.2.2.1, p ∈ fu') ∧ (∀ p ∈ newfu, p ∈ fu') ∧
        (∀ G: SlottedEGraph, (∀ p ∈ fu', EQ G p.1 p.2) → WF G → Valid G x' → EQ G x' ev) ∧
        (st.2.1[sh]? = none → ev = x' ∧ ∀ (k: Node) (e: AppliedId), hc'[k]? = some e → k = sh ∨ st.2.1[k]? = some e) := by
    rcases hcases with ⟨y, hy, he⟩ | ⟨hy, he⟩
    · refine ⟨st.2.1, (x', y) :: (newfu ++ st.2.2.1), y, he, fun _ _ h => h, hy,
        fun p hp => by simp [hp], fun p hp => by simp [hp], fun G hG _ _ => hG _ List.mem_cons_self,
        fun h => by rw [hy] at h; cases h⟩
    · refine ⟨st.2.1.insert sh x', newfu ++ st.2.2.1, x', he, ?_, by simp, fun p hp => by simp [hp],
        fun p hp => by simp [hp], fun G _ hG hv => EQ.refl hG hv, fun _ => ⟨rfl, ?_⟩⟩
      · intro k e hk
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i hks
          simp only [beq_iff_eq] at hks
          subst hks; rw [hy] at hk; cases hk
        · exact hk
      · intro k e hk
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i hks; simp only [beq_iff_eq] at hks; exact Or.inl hks.symm
        · exact Or.inr hk
  rw [hstep] at Inv' ⊢
  have hwf' : WF (gr (r.1, hc', fu', r.2.2)) := Inv'.wf
  have CR := cmpl_rh_shrink (G' := gr (r.1, hc', fu', r.2.2)) hwfc hx0 (keep := keep) (sh := st.2.2.2) rfl hwf' hsub
  obtain ⟨hR, hx01, hx1keep, hflag⟩ := CR
  have hx1s : ∀ s ∈ x1.args, s ∈ slots := fun s hs => (List.mem_filter.mp (hx1keep s hs)).1
  have hx1rd : rename_dense slots x' = x1 := rename_dense_idxOf hnd hx1s
  have hx'lt : ∀ j ∈ x'.args, j < slots.length := by
    intro j hj
    simp only [hx'_def, List.mem_map] at hj
    obtain ⟨s, hs, rfl⟩ := hj
    exact List.idxOf_lt_length_iff.mpr (hx1s s hs)
  have hx1v : Valid (gr (r.1, hc', fu', r.2.2)) x1 := hx01.2.1
  have hx'v : Valid (gr (r.1, hc', fu', r.2.2)) x' :=
    ⟨hx1v.1, hx1v.2.1.map_on (fun a ha b _ hab => (List.idxOf_inj (hx1s a ha)).mp hab), by simp [hx'_def, hx1v.2.2]⟩
  have hev_args : ∀ j ∈ ev.args, j ∈ sh.slots := fun j hj => hwf'.hashcons_slots sh ev hlook' j hj
  refine ⟨C.ref.trans hR, ?_, ?_, ?_⟩
  · -- keys are weak shapes
    intro k e hk
    by_cases hks : st.2.1[sh]? = none
    · rcases (hnew hks).2 k e hk with rfl | hk
      · obtain ⟨v, -, hw⟩ := mem_strong_shape_all hslots
        have := weak_shape_idem v
        rw [hw] at this
        exact congrArg Prod.fst this
      · exact C.kd k e hk
    · -- no new key
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hks
      have : hc' = st.2.1 := by
        rcases hcases with ⟨y', hy', he⟩ | ⟨hy', _⟩
        · rw [hstep] at he; simp only [Prod.mk.injEq] at he; exact he.2.1
        · rw [hy] at hy'; cases hy'
      rw [this] at hk
      exact C.kd k e hk
  · -- the processed entries are represented
    intro F hwfF hRF hEF hfuF e he
    have hRF' : Refines (gr st) F := hR.trans hRF
    have hEF' : EmbedAll (gr st) F := fun k e hk => hEF k e (hsub k e hk)
    rcases List.mem_append.mp he with he | he
    · exact C.emb F hwfF hRF' hEF' (fun p hp => hfuF p (hfu_old p hp)) e he
    · simp only [List.mem_singleton] at he
      subst he
      have hM := (hEF sh ev hlook').map hwfF (slots.getD · 0) hinj hev_args
      obtain ⟨k3, e3, u, he3, hund, hult, husurj, husub, hN3, hae3⟩ := hM
      -- `x0 ~ x1 = x' renamed ~ ev renamed`
      have hxev' := hxev F hfuF hwfF (hRF _ _ (EQ.refl hwf' hx'v)).1
      have hmap := hxev'.map_slots' hwfF (slots.getD · 0)
        (nodup_map_getD hx'v.2.1 hx'lt hnd)
        ((hwf'.hashcons_valid sh ev hlook').1.2.1.map_on (fun a ha b hb e =>
          hinj a (hev_args a ha) b (hev_args b hb) e))
      have e1 : x'.map_slots (slots.getD · 0) = x1 := hx1rd
      rw [e1] at hmap
      refine ⟨k3, e3, u, he3, hund, hult, husurj, ?_, ?_, ?_⟩
      · intro s hs
        have := husub s hs
        rw [slots_map_slots] at this
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp this
        exact hslots_sub _ (by simp [List.getElem?_eq_getElem (hlt i hi), List.getElem_mem])
      · exact (hRF'.NodeEQ hNE).trans hwfF hN3
      · exact (((hRF _ _ hx01).trans hwfF hmap).trans hwfF hae3)
  · -- closedness without shrinking
    intro hfl
    obtain ⟨hsf, huf⟩ := hflag hfl
    obtain ⟨hst1, hkeys⟩ := C.cl hsf
    have hr1 : r.1 = eg.uf := by rw [← hst1]; exact huf
    refine ⟨hr1, ?_⟩
    intro k v hk
    have hold : ∀ (k: Node) (v: AppliedId), st.2.1[k]? = some v →
        (strong_shape_all eg.uf (canon_node eg k)).1 = k ∧ (∀ s ∈ v.args, s ∉ k.bound_slots) ∧
        ∀ G: SlottedEGraph, WF G → Refines (gr (r.1, hc', fu', r.2.2)) G → (∀ p ∈ fu', EQ G p.1 p.2) →
          ∀ t ∈ (strong_shape_all eg.uf k).2, ∀ t' ∈ (strong_shape_all eg.uf k).2,
            EQ G (rename_dense t v) (rename_dense t' v) := by
      intro k v hk
      obtain ⟨a1, a2, a3⟩ := hkeys k v hk
      exact ⟨a1, a2, fun G hG hRG hfuG => a3 G hG (hR.trans hRG) (fun p hp => hfuG p (hfu_old p hp))⟩
    by_cases hks : st.2.1[sh]? = none
    · rcases (hnew hks).2 k v hk with rfl | hk'
      · rw [hlook'] at hk
        cases hk
        rw [(hnew hks).1]
        have hufst : eg.uf = st.1 := hst1.symm
        refine ⟨?_, ?_, ?_⟩
        · -- the new key is canonical.
          have : canon_node eg sh = sh := by
            rw [canon_node_uf (B := gr st) hufst]; exact canon_node_of_canon hshc
          rw [this, hufst]; exact hfix
        · -- the new e-class doesn't use the bound slot.
          intro s hs hsb
          simp only [hx'_def, List.mem_map] at hs
          obtain ⟨s1, hs1, rfl⟩ := hs
          have hk1 := List.mem_filter.mp (hx1keep s1 hs1)
          have hlt1 := List.idxOf_lt_length_iff.mpr hk1.1
          have : slots.getD (slots.idxOf s1) 0 ∈ (sh.map_slots (slots.getD · 0)).bound_slots := by
            rw [bound_slots_map]; exact List.mem_map_of_mem hsb
          rw [hNV.bound_slots, hnc_eq, canon_node_bound] at this
          simp only [List.getD_eq_getElem _ _ hlt1, List.getElem_idxOf] at this
          simp only [decide_eq_true_eq] at hk1
          exact hk1.2 this
        · -- symmetries: from the future unions of the variants.
          intro G hwfG hRG hfuG
          rw [hufst]
          have claim : ∀ t ∈ (strong_shape_all st.1 sh).2, EQ G x' (rename_dense t x') := by
            intro t ht
            have htlen : t.length = slots.length := by
              rw [strong_shape_length_eq ht hrange]; simp
            have ht_lt : ∀ j ∈ t, j < slots.length := fun j hj => hlt j (strong_shape_slots_sub hwfc hshv ht j hj)
            have hmem : t.map (slots.getD · 0) ∈ all := by
              have e1 := strong_shape_map hwfc hshv (f := (slots.getD · 0)) (fun a b ha hb e => hinj a ha b hb e)
              have e2 := (hNV.strong_shape hwfc hncv).2 (t.map (slots.getD · 0))
              rw [e1] at e2
              exact e2.mp (List.mem_map_of_mem ht)
            have hpair := hfuG _ (hfu_new _ (List.mem_map_of_mem (f := fun sl' => (rename_dense slots x',
              rename_dense sl' x')) hmem))
            simp only at hpair
            have g1 : (rename_dense slots x').map_slots (slots.idxOf ·) = x' := by rw [hx1rd]; rfl
            have g2 : (rename_dense (t.map (slots.getD · 0)) x').map_slots (slots.idxOf ·) = rename_dense t x' := by
              simp only [rename_dense, AppliedId.map_slots, List.map_map]
              congr 1
              apply List.map_congr_left
              intro j hj
              have hj' : j < t.length := htlen ▸ hx'lt j hj
              have htj : t[j] < slots.length := ht_lt _ (List.getElem_mem hj')
              simp [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem htj, List.Nodup.idxOf_getElem hnd]
            have n1 : ((rename_dense slots x').args.map (slots.idxOf ·)).Nodup := by
              have := congrArg AppliedId.args g1
              simp only [AppliedId.map_slots] at this
              rw [this]; exact hx'v.2.1
            have n2 : ((rename_dense (t.map (slots.getD · 0)) x').args.map (slots.idxOf ·)).Nodup := by
              have := congrArg AppliedId.args g2
              simp only [AppliedId.map_slots] at this
              rw [this]
              exact nodup_map_getD hx'v.2.1 (fun j hj => htlen ▸ hx'lt j hj) (strong_shape_facts hwfc hshv ht).1
            have hm := hpair.map_slots' hwfG (slots.idxOf ·) n1 n2
            rw [g1, g2] at hm
            exact hm
          intro t ht t' ht'
          exact ((claim t ht).symm hwfG).trans hwfG (claim t' ht')
      · exact hold k v hk'
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hks
      have : hc' = st.2.1 := by
        rcases hcases with ⟨y', hy', he⟩ | ⟨hy', _⟩
        · rw [hstep] at he; simp only [Prod.mk.injEq] at he; exact he.2.1
        · rw [hy] at hy'; cases hy'
      rw [this] at hk
      exact hold k v hk

/-! ## The fold -/

theorem cinv_fold (I: SoundInv input eg) (hwf: WF eg) :
    (l: List (Node × AppliedId)) → (∀ e ∈ l, eg.hashcons[e.1]? = some e.2) → {st: RHState} → RHInv I st →
    {done: List (Node × AppliedId)} → CInv eg st done →
    CInv eg (l.foldl (fun a b => rh_step eg a b.1 b.2) st) (done ++ l)
  | [], _, _, _, _, C => by simpa using C
  | e :: l, hl, _, Inv, _, C => by
    have C' := cinv_step I hwf Inv C e.1 e.2 (hl e List.mem_cons_self)
    have := cinv_fold I hwf l (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
      (rh_step_sound I hwf Inv e.1 e.2 (hl e List.mem_cons_self)) C'
    simpa [List.append_assoc] using this

/-! ## `rebuild_hashcons` -/

theorem cmpl_rebuild_hashcons {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg)
    (acc: List (AppliedId × AppliedId)) (av: ∀ e ∈ acc, Valid eg e.1 ∧ Valid eg e.2)
    (ap: ∀ e ∈ acc, Proof input (I.inst e.1) (I.inst e.2)) :
    Refines eg (rebuild_hashcons eg acc).1 ∧ KeysDense (rebuild_hashcons eg acc).1 ∧
    (∀ p ∈ acc, p ∈ (rebuild_hashcons eg acc).2) ∧
    (∀ F: SlottedEGraph, WF F → Refines (rebuild_hashcons eg acc).1 F → EmbedAll (rebuild_hashcons eg acc).1 F →
      (∀ p ∈ (rebuild_hashcons eg acc).2, EQ F p.1 p.2) → EmbedAll eg F) ∧
    ((∀ p ∈ (rebuild_hashcons eg acc).2, EQ (rebuild_hashcons eg acc).1 p.1 p.2) →
      Closed (rebuild_hashcons eg acc).1) := by
  let st := eg.hashcons.fold (rh_step eg) (eg.uf, ∅, [], false)
  let Inv : RHInv I st := by
    show RHInv I (eg.hashcons.fold (rh_step eg) (eg.uf, ∅, [], false))
    rw [Std.HashMap.fold_eq_foldl_toList]
    exact rh_fold I hwf _ (fun e he => Std.HashMap.mem_toList_iff_getElem?_eq_some.mp he) (rh_init I hwf)
  have CI : CInv eg st eg.hashcons.toList := by
    show CInv eg (eg.hashcons.fold (rh_step eg) (eg.uf, ∅, [], false)) eg.hashcons.toList
    rw [Std.HashMap.fold_eq_foldl_toList]
    have := cinv_fold I hwf eg.hashcons.toList (fun e he => Std.HashMap.mem_toList_iff_getElem?_eq_some.mp he)
      (rh_init I hwf) (cinv_init eg)
    simpa using this
  have hall : ∀ (k: Node) (e: AppliedId), eg.hashcons[k]? = some e → (k, e) ∈ eg.hashcons.toList :=
    fun k e h => Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h
  have av' : ∀ e ∈ acc ++ st.2.2.1, Valid (gr st) e.1 ∧ Valid (gr st) e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨Inv.mono _ (av e he).1, Inv.mono _ (av e he).2⟩
    · exact Inv.fv e he
  let ap' : ∀ e ∈ acc ++ st.2.2.1, Proof input (Inv.I'.inst e.1) (Inv.I'.inst e.2) := fun e he =>
    if h1 : e ∈ acc then by
      rw [Inv.ext.inst_eq (av e h1).1, Inv.ext.inst_eq (av e h1).2]; exact ap e h1
    else Inv.fp e ((List.mem_append.mp he).resolve_left h1)
  rw [rebuild_hashcons_eq]
  show _ ∧ _ ∧ (∀ p ∈ acc, p ∈ (rh_finish st acc).2) ∧ _ ∧ _
  unfold rh_finish
  by_cases hsh : st.2.2.2 = true
  · rw [ite_eq_left hsh]
    have IH := cmpl_rebuild_hashcons Inv.I' Inv.wf (acc ++ st.2.2.1) av' ap'
    obtain ⟨i1, i2, i3, i4, i5⟩ := IH
    refine ⟨CI.ref.trans i1, i2, fun p hp => i3 p (List.mem_append_left _ hp), ?_, i5⟩
    intro F hwfF hRF hEF hfuF k e he
    exact CI.emb F hwfF (i1.trans hRF) (i4 F hwfF hRF hEF hfuF)
      (fun p hp => hfuF p (i3 p (List.mem_append_right _ hp))) (k, e) (hall k e he)
  · rw [ite_eq_right hsh]
    have hfl : st.2.2.2 = false := by simpa using hsh
    refine ⟨CI.ref, CI.kd, fun p hp => List.mem_append_left _ hp, ?_, ?_⟩
    · intro F hwfF hRF hEF hfuF k e he
      exact CI.emb F hwfF hRF hEF (fun p hp => hfuF p (List.mem_append_right _ hp)) (k, e) (hall k e he)
    · intro hfu
      obtain ⟨huf, hkeys⟩ := CI.cl hfl
      have huf' : (gr st).uf = eg.uf := huf
      refine ⟨Inv.wf, ?_, ?_, ?_⟩
      · intro k v hk
        have := (hkeys k v hk).1
        rw [canon_node_uf (B := eg) huf', huf']
        exact this
      · intro k v hk
        exact (hkeys k v hk).2.1
      · intro k v hk
        rw [huf']
        exact (hkeys k v hk).2.2 (gr st) Inv.wf (Refines.refl _) (fun p hp => hfu p (List.mem_append_right _ hp))
termination_by μ eg
decreasing_by exact MLt.lex (Inv.lt hsh)

/-! ## `rebuild` -/

theorem union_all_hashcons : (L: List (AppliedId × AppliedId)) → (st: SlottedEGraph × Bool) →
    (L.foldl ua_step st).1.hashcons = st.1.hashcons
  | [], _ => rfl
  | e :: L, st => (union_all_hashcons L (ua_step st e)).trans rfl

theorem cmpl_rebuild {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) (fu: List (AppliedId × AppliedId))
    (fv: ∀ e ∈ fu, Valid eg e.1 ∧ Valid eg e.2) (fp: ∀ e ∈ fu, Proof input (I.inst e.1) (I.inst e.2))
    (_hkd: KeysDense eg) (hcl: (∀ p ∈ fu, EQ eg p.1 p.2) → Closed eg) :
    Grows eg (rebuild eg fu) ∧ (∀ p ∈ fu, EQ (rebuild eg fu) p.1 p.2) ∧ Closed (rebuild eg fu) := by
  let r := union_all eg fu
  let U0 : UAInv I (eg, false) :=
    { I' := I, ext := fun _ _ => rfl, wf := hwf, mono := fun _ h => h, le := Or.inl rfl
      lt := fun h => absurd h (by simp) }
  let U : UAInv I r := by
    show UAInv I (fu.foldl ua_step (eg, false))
    exact ua_fold I hwf fv fp fu (fun _ h => h) U0
  have CU : Refines eg r.1 ∧ (∀ e ∈ fu, EQ r.1 e.1 e.2) ∧ (r.2 = false → r.1 = eg) :=
    cmpl_ua_fold I hwf fv fp fu (fun _ h => h) U0
  have hhc : r.1.hashcons = eg.hashcons := union_all_hashcons fu (eg, false)
  have gU : Grows eg r.1 := Refines.grows CU.1 hhc
  rw [rebuild_eq]
  show Grows eg (rb_finish r) ∧ (∀ p ∈ fu, EQ (rb_finish r) p.1 p.2) ∧ Closed (rb_finish r)
  unfold rb_finish
  by_cases hd : r.2 = true
  · rw [ite_eq_left hd]
    let H := sound_rebuild_hashcons U.I' U.wf [] (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    have CH := cmpl_rebuild_hashcons U.I' U.wf [] (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    obtain ⟨c1, c2, -, c4, c5⟩ := CH
    have IH := cmpl_rebuild H.I' H.wf (rebuild_hashcons r.1 []).2 H.fv H.fp c2 c5
    have hwfR := (sound_rebuild H.I' H.wf (rebuild_hashcons r.1 []).2 H.fv H.fp).wf
    have gR : Grows r.1 (rebuild (rebuild_hashcons r.1 []).1 (rebuild_hashcons r.1 []).2) :=
      grows_of_embed U.wf hwfR (c1.trans IH.1.eq) (c4 _ hwfR IH.1.eq (embed_of_grows H.wf c2 IH.1) IH.2.1)
    exact ⟨gU.trans gR, fun p hp => gR.eq _ _ (CU.2.1 p hp), IH.2.2⟩
  · rw [ite_eq_right hd]
    have e : r.1 = eg := CU.2.2 (by simpa using hd)
    have hfu : ∀ p ∈ fu, EQ eg p.1 p.2 := fun p hp => e ▸ CU.2.1 p hp
    rw [e]
    exact ⟨Grows.refl eg, hfu, hcl hfu⟩
termination_by μ eg
decreasing_by exact MLt.lex (H.le.trans_lt (U.lt hd))

/-! ## `union_rebuild` -/

theorem closed_kd (hC: Closed eg) : KeysDense eg := by
  intro k e he
  have hv : NodeValid eg k := (hC.wf.hashcons_valid k e he).2
  have hCv := valid_canon hC.wf hv
  obtain ⟨⟨v, -, hvb⟩, -⟩ := strong_shape_min (mem_node_variants_self hC.wf hCv)
  have hkey := hC.key k e he
  rw [hkey] at hvb
  have := weak_shape_idem v
  rw [hvb] at this
  exact congrArg Prod.fst this

theorem cmpl_union_rebuild {eg: SlottedEGraph} (I: SoundInv input eg) (hC: Closed eg) {x y: AppliedId}
    (hx: Valid eg x) (hy: Valid eg y) (p: Proof input (I.inst x) (I.inst y)) :
    Grows eg (union_rebuild eg x y) ∧ EQ (union_rebuild eg x y) x y ∧ Closed (union_rebuild eg x y) := by
  have := cmpl_rebuild I hC.wf [(x, y)] (by simp [hx, hy]) (fun e he => by
    rw [List.mem_singleton] at he; subst he; exact p) (closed_kd hC) (fun _ => hC)
  exact ⟨this.1, this.2.1 (x, y) List.mem_cons_self, this.2.2⟩

end Slotted
