module

public import SlottedLean.Completeness.AddTerm

@[expose] public section

/-! Adding terms keeps an e-graph closed. -/

namespace Slotted

variable {input: Input} {eg: SlottedEGraph}

/-! ## The group of a new e-class -/

theorem new_group_facts {slots free: List Slot} (hnd: (rename_dense slots ⟨0, free⟩).args.Nodup) :
    (L: List (List Slot)) → (g: PermGroup) → AllPerm free.length g.perms →
    AllPerm free.length (L.foldl (new_group_step slots free) g).perms ∧
    (∀ q ∈ g.perms, q ∈ (L.foldl (new_group_step slots free) g).perms) ∧
    ∀ sl ∈ L, ∀ p, perm_between free.length (rename_dense slots ⟨0, free⟩) (rename_dense sl ⟨0, free⟩) = some p →
      p ∈ (L.foldl (new_group_step slots free) g).perms
  | [], g, hg => ⟨hg, fun _ h => h, by simp⟩
  | sl :: L, g, hg => by
    have hstep : AllPerm free.length (new_group_step slots free g sl).perms ∧
        (∀ q ∈ g.perms, q ∈ (new_group_step slots free g sl).perms) ∧
        ∀ p, perm_between free.length (rename_dense slots ⟨0, free⟩) (rename_dense sl ⟨0, free⟩) = some p →
          p ∈ (new_group_step slots free g sl).perms := by
      unfold new_group_step
      split
      · rename_i p hp
        have hperm := perm_between_isPerm hp hnd
        refine ⟨allPerm_add_generator hg hperm, fun q hq => mem_add_generator hg hperm hq, ?_⟩
        intro p' hp'
        rw [hp] at hp'; cases hp'
        exact subset_compose_closure _ (allPerm_insert hg hperm) (by rw [Std.HashSet.mem_insert]; simp)
      · rename_i hp
        exact ⟨hg, fun _ h => h, fun p hp' => by rw [hp] at hp'; cases hp'⟩
    obtain ⟨h1, h2, h3⟩ := new_group_facts hnd L _ hstep.1
    refine ⟨h1, fun q hq => h2 q (hstep.2.1 q hq), ?_⟩
    intro sl' hsl' p hp
    rcases List.mem_cons.mp hsl' with rfl | hsl'
    · exact h2 p (hstep.2.2 p hp)
    · exact h3 sl' hsl' p hp

theorem perm_between_some {n: ℕ} {x y: AppliedId} (hx: x.args.length = n) (hy: y.args.length = n)
    (h: ∀ a ∈ x.args, a ∈ y.args) : ∃ p, perm_between n x y = some p := by
  unfold perm_between
  rw [if_pos ⟨hx, hy, List.all_eq_true.mpr (fun a ha => by simpa using h a ha)⟩]
  exact ⟨_, rfl⟩

/-! ## Adding an e-node keeps the e-graph closed -/

theorem closed_add_node (I: SoundInv input eg) (hC: Closed eg) (n: Node) (hn: NodeValid eg n) :
    Closed (add_node eg n).1 := by
  have hwf := hC.wf
  have R := sound_add_node I hwf n hn
  -- the hit case doesn't change the e-graph.
  cases hlook : eg.hashcons[(strong_shape_all eg.uf (canon_node eg n)).1]? with
  | some x =>
    have : (add_node eg n).1 = eg := by rw [add_node_eq, hlook]
    rw [this]; exact hC
  | none =>
  have hCv : NodeValid eg (canon_node eg n) := valid_canon hwf hn
  have hCc := canon_canon_node hwf hn
  set C := canon_node eg n
  set sh := (strong_shape_all eg.uf C).1
  set all := (strong_shape_all eg.uf C).2
  set slots := all.headD []
  have hsl : slots ∈ all := headD_mem (strong_shape_all_ne_nil (mem_node_variants_self hwf hCv))
  obtain ⟨hnd, hlt, hsurj, -⟩ := strong_shape_facts hwf hCv hsl
  obtain ⟨hshv, hshc, hfix, hrange, hNV⟩ := strong_shape_key hwf hCv hCc hsl
  set free := new_free sh slots
  set G := new_group slots all free
  have hadd : add_node eg n = (alloc eg sh free G, rename_dense slots ⟨eg.uf.classes.length, free⟩) := by
    rw [add_node_eq, hlook]
  have hext : EGExt eg (alloc eg sh free G) := ext_alloc hlook free G
  have hwf' : WF (alloc eg sh free G) := by have := R.wf; rwa [hadd] at this
  have hfree_lt : ∀ j ∈ free, j < slots.length := by
    intro j hj; simp only [free, new_free, List.mem_filter, List.mem_range] at hj; exact hj.1
  have hfree_nd : free.Nodup := List.nodup_range.filter _
  rw [hadd]
  refine ⟨hwf', ?_, ?_, ?_⟩
  · -- keys
    intro n' e' he'
    rw [alloc_lookup] at he'
    split at he'
    · rename_i h; subst h
      rw [hext.canon_eq hwf hshv, canon_node_of_canon hshc, hext.strong_shape_eq hshv, hfix]
    · have hv' := (hwf.hashcons_valid n' e' he').2
      rw [hext.canon_eq hwf hv', hext.strong_shape_eq (valid_canon hwf hv')]
      exact hC.key n' e' he'
  · -- bound slots
    intro n' e' he'
    rw [alloc_lookup] at he'
    split at he'
    · rename_i h; subst h
      cases he'
      intro s hs
      simp only [free, new_free, List.mem_filter, decide_eq_true_eq] at hs
      exact hs.2
    · exact hC.bound n' e' he'
  · -- symmetries
    intro n' e' he'
    rw [alloc_lookup] at he'
    split at he'
    · rename_i h; subst h
      cases he'
      rw [hext.strong_shape_eq hshv]
      -- every slot list `t` of the key is related to the identity by the group.
      set x : AppliedId := ⟨eg.num_classes, free⟩
      have hk : eg.num_classes = eg.uf.classes.length := rfl
      have hxv : Valid (alloc eg sh free G) x :=
        ⟨by rw [alloc_num_classes]; exact Nat.lt_succ_self _, hfree_nd, by rw [alloc_arity_self]⟩
      have hleader : (alloc eg sh free G).is_leader eg.num_classes := by
        simp [SlottedEGraph.is_leader, alloc_cls_self]
      have hx_eq : rename_dense (List.range slots.length) x = x := by
        simp only [rename_dense, AppliedId.mk.injEq, true_and, x]
        conv => rhs; rw [← List.map_id free]
        apply List.map_congr_left
        intro j hj
        simp [List.getElem?_range (hfree_lt j hj), hfree_lt j hj]
      have claim : ∀ t ∈ (strong_shape_all eg.uf sh).2, EQ (alloc eg sh free G) x (rename_dense t x) := by
        intro t ht
        have htlen : t.length = slots.length := by
          rw [strong_shape_length_eq ht hrange]; simp
        obtain ⟨w, hw, hww⟩ := mem_strong_shape_all ht
        rw [hfix] at hww
        obtain ⟨htnd, -, hspec⟩ := weak_shape_spec w
        rw [hww] at htnd hspec
        have hNVw : NV eg sh w := mem_node_variants_iff.mp hw
        -- `t` maps the free positions onto the free positions.
        have ht_lt : ∀ j ∈ t, j < slots.length := fun j hj =>
          hlt j (strong_shape_slots_sub hwf hshv ht j hj)
        have honto : ∀ i ∈ free, ∃ j ∈ free, t.getD j 0 = i := by
          intro i hi
          simp only [free, new_free, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
          have hi_sl : i ∈ sh.slots := hsurj i hi.1
          have hi_w : i ∈ w.slots := NV.slots_sub hwf (hNVw.valid hwf hshv) (hNVw.symm hwf hshv) i |> fun h => by
            -- `sh` is a variant of `w`, so its slots are slots of `w`.
            exact NV.slots_sub hwf (hNVw.valid hwf hshv) (hNVw.symm hwf hshv) i hi_sl
          rw [← hspec, slots_map_slots] at hi_w
          obtain ⟨j, hj, hji⟩ := List.mem_map.mp hi_w
          refine ⟨j, ?_, hji⟩
          simp only [free, new_free, List.mem_filter, List.mem_range, decide_eq_true_eq]
          refine ⟨hlt j hj, fun hjb => hi.2 ?_⟩
          have : t.getD j 0 ∈ w.bound_slots := by
            rw [← hspec, bound_slots_map]; exact List.mem_map_of_mem hjb
          rw [hNVw.bound_slots] at this
          exact hji ▸ this
        -- the corresponding slot list of `C` yields a generator of the group.
        set sl' := t.map (slots.getD · 0)
        have hsl' : sl' ∈ all := by
          have e1 := strong_shape_map hwf hshv (f := (slots.getD · 0))
            (fun a b ha hb => getD_inj_lt hnd a b (hlt a ha) (hlt b hb))
          have e2 := (hNV.strong_shape hwf hCv).2 sl'
          rw [e1] at e2
          exact e2.mp (List.mem_map_of_mem ht)
        have hcont : ∀ a ∈ (rename_dense slots ⟨0, free⟩).args, a ∈ (rename_dense sl' ⟨0, free⟩).args := by
          intro a ha
          simp only [rename_dense, List.mem_map] at ha ⊢
          obtain ⟨i, hi, rfl⟩ := ha
          obtain ⟨j, hj, hji⟩ := honto i hi
          refine ⟨j, hj, ?_⟩
          have hj' : j < t.length := htlen ▸ hfree_lt j hj
          subst hji
          simp [sl', List.getElem?_eq_getElem hj']
        obtain ⟨p, hp⟩ := perm_between_some (n := free.length) (by simp [rename_dense]) (by simp [rename_dense]) hcont
        have hnd0 : (rename_dense slots ⟨0, free⟩).args.Nodup := nodup_map_getD hfree_nd hfree_lt hnd
        have hpG : p ∈ G.perms :=
          (new_group_facts hnd0 all _ (allPerm_trivial _)).2.2 sl' hsl' p hp
        have hperm := perm_between_isPerm hp hnd0
        have hpm := perm_between_map hp
        -- `p` relates `free` and `free.map t`.
        have hvar : free = p.map ((free.map (t.getD · 0)).getD · 0) := by
          simp only [rename_dense] at hpm
          set F := free.map (t.getD · 0)
          have hFlen : F.length = free.length := by simp [F]
          have e : free.map (sl'.getD · 0) = F.map (slots.getD · 0) := by
            simp only [F, List.map_map]
            apply List.map_congr_left
            intro j hj
            have hj' : j < t.length := htlen ▸ hfree_lt j hj
            simp [sl', List.getElem?_eq_getElem hj']
          rw [e] at hpm
          have e3 : p.map ((F.map (slots.getD · 0)).getD · 0) = (p.map (F.getD · 0)).map (slots.getD · 0) := by
            conv_rhs => rw [List.map_map]
            apply List.map_congr_left
            intro q hq
            have hq' : q < F.length := hFlen ▸ hperm.lt hq
            rw [Function.comp_apply, List.getD_eq_getElem _ _ (by simpa using hq'), List.getD_eq_getElem _ _ hq',
              List.getElem_map]
          rw [e3] at hpm
          have hF_lt : ∀ a ∈ p.map (F.getD · 0), a < slots.length := by
            intro a ha
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
            have hq' : q < F.length := hFlen ▸ hperm.lt hq
            rw [List.getD_eq_getElem _ _ hq']
            simp only [F, List.getElem_map]
            have hfq : free[q]'(by simpa [F] using hq') < t.length := htlen ▸ hfree_lt _ (List.getElem_mem _)
            rw [List.getD_eq_getElem _ _ hfq]
            exact ht_lt _ (List.getElem_mem _)
          have hlen' : (p.map (F.getD · 0)).length = free.length := by simp [hperm.length]
          apply List.ext_getElem hlen'.symm
          intro i h1 h2
          have e2 := congrArg (·[i]?) hpm
          simp only [List.getElem?_map, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1,
            Option.map_some, Option.some.injEq] at e2
          have := getD_inj_lt hnd _ _ (hF_lt _ (List.getElem_mem h2)) (hfree_lt _ (List.getElem_mem h1)) e2
          simpa using this.symm
        have htv : Valid (alloc eg sh free G) (rename_dense t x) :=
          ⟨hxv.1, nodup_map_getD hfree_nd (fun j hj => htlen ▸ hfree_lt j hj) htnd,
            by simp [rename_dense, x, alloc_arity_self]⟩
        refine (EQ.canon_iff hwf' hxv htv (find_of_leader hleader) (find_of_leader hleader)).mpr ⟨rfl, ?_⟩
        simp only [alloc_cls_self, x]
        exact ⟨p, hpG, hvar⟩
      intro t ht t' ht'
      exact ((claim t ht).symm hwf').trans hwf' (claim t' ht')
    · have hv' := (hwf.hashcons_valid n' e' he').2
      rw [hext.strong_shape_eq hv']
      intro s hs s' hs'
      exact hext.EQ hwf (hC.sym n' e' he' s hs s' hs')

mutual
theorem closed_add_term' {eg: SlottedEGraph} (I: SoundInv input eg) (hC: Closed eg) : (t: Term) →
    Closed (add_term eg t).1
  | .Var v => closed_add_node I hC (.Var v) (by simp [NodeValid, Node.children])
  | .Bind v t =>
    let A := sound_add_term I hC.wf t
    closed_add_node A.I' (closed_add_term' I hC t) _ (by simpa [NodeValid, Node.children] using A.valid)
  | .App f ts =>
    let A := sound_add_terms I hC.wf ts
    closed_add_node A.I' (closed_add_terms' I hC ts) _ A.valid

theorem closed_add_terms' {eg: SlottedEGraph} (I: SoundInv input eg) (hC: Closed eg) : (ts: List Term) →
    Closed (add_terms eg ts).1
  | [] => hC
  | t :: ts =>
    let A := sound_add_term I hC.wf t
    closed_add_terms' A.I' (closed_add_term' I hC t) ts
end

theorem closed_add_term {eg: SlottedEGraph} (I: SoundInv input eg) (hC: Closed eg) (t: Term) :
    Closed (add_term eg t).1 := closed_add_term' I hC t

theorem closed_empty : Closed empty_SlottedEGraph where
  wf := wf_empty
  key := by intro n e h; simp [empty_SlottedEGraph] at h
  bound := by intro n e h; simp [empty_SlottedEGraph] at h
  sym := by intro n e h; simp [empty_SlottedEGraph] at h

end Slotted
