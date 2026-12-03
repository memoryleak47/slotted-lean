module

public import SlottedLean.Completeness.ClosedAdd

@[expose] public section

/-! Changing the union-find (shrinking, adding symmetries, moving e-classes) keeps all equalities. -/

namespace Slotted

variable {input: Input} {eg: SlottedEGraph}

-- All equalities of `eg` hold in `eg'`.
def Refines (eg eg': SlottedEGraph) : Prop := ∀ x y, EQ eg x y → EQ eg' x y

theorem Refines.refl (eg: SlottedEGraph) : Refines eg eg := fun _ _ h => h
theorem Refines.trans {eg1 eg2 eg3: SlottedEGraph} (h12: Refines eg1 eg2) (h23: Refines eg2 eg3) : Refines eg1 eg3 :=
  fun x y h => h23 x y (h12 x y h)

theorem Refines.valid {eg': SlottedEGraph} (hwf: WF eg) (h: Refines eg eg') {x: AppliedId} (hx: Valid eg x) :
    Valid eg' x := (h x x (EQ.refl hwf hx)).1

theorem Refines.NodeEQ {eg': SlottedEGraph} (h: Refines eg eg') {n m: Node} (hnm: NodeEQ eg n m) : NodeEQ eg' n m := by
  cases n <;> cases m <;> simp only [Slotted.NodeEQ] at hnm ⊢
  · exact hnm
  · exact ⟨hnm.1, h _ _ hnm.2⟩
  · exact ⟨hnm.1, hnm.2.imp (fun _ _ e => h _ _ e)⟩

-- Changing only the union-find keeps the hashcons entries.
theorem Refines.grows {eg': SlottedEGraph} (h: Refines eg eg') (hh: eg'.hashcons = eg.hashcons) : Grows eg eg' := by
  refine ⟨h, fun N a r => ?_⟩
  obtain ⟨n, e, s, h1, h2, h3, h3', h3'', h4, h5⟩ := r
  exact ⟨n, e, s, by rw [hh]; exact h1, h2, h3, h3', h3'', h.NodeEQ h4, h _ _ h5⟩

theorem EQ.of_find_eq (hwf: WF eg) {a b: AppliedId} (ha: Valid eg a) (hb: Valid eg b)
    (h: eg.uf.find a = eg.uf.find b) : EQ eg a b := by
  have v := valid_find hwf a ha
  refine (EQ.iff hwf).mpr ⟨ha, hb, by rw [h], ?_⟩
  rw [← h]
  exact GVariant.refl (hwf.group_id _ v.1) v.2.2

/-! ## Rerouting leaders -/

-- `eg'` only changes leaders of `eg`, and the symmetries of these leaders still hold in `eg'`.
structure Reroute (eg eg': SlottedEGraph) : Prop where
  num : eg.num_classes ≤ eg'.num_classes
  arity : ∀ i < eg.num_classes, eg'.arity i = eg.arity i
  nonleader : ∀ i < eg.num_classes, ¬ eg.is_leader i → eg'.cls i = eg.cls i
  transfer : ∀ i < eg.num_classes, eg.is_leader i → ∀ p ∈ (eg.cls i).group.perms, ∀ u: List Slot, u.Nodup →
    u.length = eg.arity i → EQ eg' ⟨i, p.map (u.getD · 0)⟩ ⟨i, u⟩

section
variable {eg': SlottedEGraph} (h: Reroute eg eg')
include h

theorem Reroute.valid {x: AppliedId} (hx: Valid eg x) : Valid eg' x :=
  ⟨Nat.lt_of_lt_of_le hx.1 h.num, hx.2.1, by rw [h.arity _ hx.1]; exact hx.2.2⟩

theorem Reroute.find_eq (hwf: WF eg) (z: AppliedId) (hz: Valid eg z) :
    eg'.uf.find z = eg'.uf.find (eg.uf.find z) := by
  by_cases hl : z.id = (eg.cls z.id).leader.id
  · rw [find_self (eg := eg) hl]
  · have hc := h.nonleader z.id hz.1 (fun h' => hl h'.symm)
    rw [find_step (eg := eg) hl, find_step (eg := eg') (by rw [hc]; exact hl), hc]
    exact Reroute.find_eq hwf _ (valid_apply_uf_entry hwf hz)
termination_by (eg.arity z.id, z.id)
decreasing_by exact find_step_decreasing hwf hz hl

theorem Reroute.refines (hwf: WF eg) (hwf': WF eg') : Refines eg eg' := by
  intro x y hxy
  obtain ⟨hx, hy, hid, p, hp, hv⟩ := (EQ.iff hwf).mp hxy
  have vfx := valid_find hwf x hx
  have vfy := valid_find hwf y hy
  have hlead := find_leader hwf x hx
  have t := h.transfer _ vfx.1 hlead p hp (eg.uf.find y).args vfy.2.1 (by rw [hid]; exact vfy.2.2)
  have e1 : (⟨(eg.uf.find x).id, p.map ((eg.uf.find y).args.getD · 0)⟩ : AppliedId) = eg.uf.find x := by
    rw [← hv]
  have e2 : (⟨(eg.uf.find x).id, (eg.uf.find y).args⟩ : AppliedId) = eg.uf.find y := by
    rw [hid]
  rw [e1, e2] at t
  have ex : EQ eg' x (eg.uf.find x) :=
    EQ.of_find_eq hwf' (h.valid hx) (h.valid vfx) (by rw [h.find_eq hwf x hx, h.find_eq hwf _ vfx, find_find hwf x hx])
  have ey : EQ eg' (eg.uf.find y) y :=
    EQ.of_find_eq hwf' (h.valid vfy) (h.valid hy) (by rw [h.find_eq hwf y hy, h.find_eq hwf _ vfy, find_find hwf y hy])
  exact (ex.trans hwf' t).trans hwf' ey

end

-- A leader which stays a leader, keeping its symmetries.
theorem transfer_of_leader {eg eg': SlottedEGraph} (hwf: WF eg) (hwf': WF eg') {i: ℕ} (hi: i < eg.num_classes)
    (hi': i < eg'.num_classes) (hl: eg'.is_leader i) (har: eg'.arity i = eg.arity i)
    (hsub: ∀ p ∈ (eg.cls i).group.perms, p ∈ (eg'.cls i).group.perms) :
    ∀ p ∈ (eg.cls i).group.perms, ∀ u: List Slot, u.Nodup → u.length = eg.arity i →
      EQ eg' ⟨i, p.map (u.getD · 0)⟩ ⟨i, u⟩ := by
  intro p hp u hu hlen
  have hperm : IsPerm (eg.arity i) p := hwf.group_perm i hi p hp
  have v1 : Valid eg' ⟨i, p.map (u.getD · 0)⟩ :=
    ⟨hi', hperm.variant_nodup hu hlen, by simp [hperm.length, har]⟩
  have v2 : Valid eg' ⟨i, u⟩ := ⟨hi', hu, by rw [har]; exact hlen⟩
  exact (EQ.canon_iff hwf' v1 v2 (find_of_leader hl) (find_of_leader hl)).mpr ⟨rfl, p, hsub p hp, rfl⟩

/-! ## Adding symmetries -/

theorem reroute_set_group {i: Id} (hi: i < eg.num_classes) (hl: eg.is_leader i) {g: PermGroup}
    (hsub: ∀ p ∈ (eg.cls i).group.perms, p ∈ g.perms) (hwf: WF eg)
    (hwf': WF (set_cls eg i { eg.cls i with group := g })) : Reroute eg (set_cls eg i { eg.cls i with group := g }) := by
  have hc := set_cls_cls (eg := eg) (c := { eg.cls i with group := g }) hi
  have har : ∀ j, (set_cls eg i { eg.cls i with group := g }).arity j = eg.arity j :=
    set_cls_arity (c := { eg.cls i with group := g }) hi rfl
  refine ⟨by rw [set_cls_num], fun j _ => har j, ?_, ?_⟩
  · intro j _ hj
    rw [hc, ite_eq_right]
    rintro rfl; exact hj hl
  · intro j hj hlj
    apply transfer_of_leader hwf hwf' hj (by rw [set_cls_num]; exact hj) ?_ (har j) ?_
    · rw [set_cls_is_leader hi]
      split
      · subst_vars; exact hl
      · exact hlj
    · intro p hp
      rw [hc]
      split
      · subst_vars; exact hsub p hp
      · exact hp

/-! ## Shrinking -/

theorem reroute_shrunk {x0: AppliedId} {kept: List ℕ} (hx0: x0.id < eg.num_classes) (hl: eg.is_leader x0.id)
    (_hnd: kept.Nodup) (hlt: ∀ k ∈ kept, k < eg.arity x0.id)
    (hcl: ∀ σ ∈ (eg.cls x0.id).group.perms, ∀ k ∈ kept, σ.getD k 0 ∈ kept)
    (hwf: WF eg) (hwf': WF (shrunk eg x0 kept)) : Reroute eg (shrunk eg x0 kept) := by
  refine ⟨by rw [shrunk_num]; omega, fun j hj => shrunk_arity_lt hx0 hj, ?_, ?_⟩
  · intro j hj hlj
    apply shrunk_cls_lt hx0 hj
    rintro rfl; exact hlj hl
  · intro j hj hlj
    by_cases hjx : j = x0.id
    · subst hjx
      intro p hp u hu hlen
      have hperm : IsPerm (eg.arity x0.id) p := hwf.group_perm _ hx0 p hp
      have hk_lead : (shrunk eg x0 kept).is_leader eg.num_classes := by
        simp [SlottedEGraph.is_leader, shrunk_cls_new hx0, new_class]
      have hcls : ((shrunk eg x0 kept).cls x0.id).leader = ⟨eg.num_classes, kept⟩ := by
        rw [shrunk_cls_x0 hx0]
      have hne : eg.num_classes ≠ x0.id := Nat.ne_of_gt hx0
      have v1 : Valid (shrunk eg x0 kept) ⟨x0.id, p.map (u.getD · 0)⟩ :=
        valid_shrunk hx0 ⟨hx0, hperm.variant_nodup hu hlen, by simp [hperm.length]⟩
      have v2 : Valid (shrunk eg x0 kept) ⟨x0.id, u⟩ := valid_shrunk hx0 ⟨hx0, hu, hlen⟩
      refine (EQ.iff hwf').mpr ⟨v1, v2, ?_⟩
      rw [find_moved (z := ⟨x0.id, p.map (u.getD · 0)⟩) rfl hne hk_lead hcls,
        find_moved (z := ⟨x0.id, u⟩) rfl hne hk_lead hcls]
      refine ⟨rfl, ?_⟩
      simp only [apply_uf_entry, shrunk_cls_new hx0, new_class]
      refine ⟨restrict_perm kept p, mem_restrict_group.mpr ⟨p, hp, rfl⟩, ?_⟩
      exact restrict_variant hlt hperm (hcl p hp) u hlen
    · apply transfer_of_leader hwf hwf' hj (by rw [shrunk_num]; omega) ?_ (shrunk_arity_lt hx0 hj) ?_
      · simp only [SlottedEGraph.is_leader, shrunk_cls_lt hx0 hj hjx]; exact hlj
      · intro p hp; rw [shrunk_cls_lt hx0 hj hjx]; exact hp

-- Everything about the kept positions of a shrinking step.
theorem shrink_kept_facts (hwf: WF eg) {x0: AppliedId} (hx0: Valid eg x0) (keep: List Slot) :
    (shrink_kept eg.uf x0 keep).Nodup ∧ (∀ k ∈ shrink_kept eg.uf x0 keep, k < eg.arity x0.id) ∧
    ∀ σ ∈ (eg.cls x0.id).group.perms, ∀ k ∈ shrink_kept eg.uf x0 keep, σ.getD k 0 ∈ shrink_kept eg.uf x0 keep := by
  refine ⟨List.nodup_range.filter _, ?_, ?_⟩
  · intro k hk
    simp only [shrink_kept, kept_of, List.mem_filter, List.mem_range] at hk
    exact hk.1
  · intro σ hσ k hk
    have hR0 : ∀ r ∈ (x0.args.filter (· ∉ keep)).map (x0.args.idxOf ·), r < eg.arity x0.id := by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      have := List.idxOf_lt_length_iff.mpr (List.mem_filter.mp hs).1
      rw [hx0.2.2] at this
      exact this
    exact kept_closed (hwf.group_perm _ hx0.1) (hwf.group_closed _ hx0.1) hR0 hσ hk

theorem cmpl_shrink (hwf: WF eg) {x: AppliedId} (hx: Valid eg x) {keep: List Slot} {uf': UnionFind} {x': AppliedId}
    (h: eg.uf.shrink x keep = some (uf', x')) (hwf': WF { eg with uf := uf' }) :
    Refines eg { eg with uf := uf' } ∧ EQ { eg with uf := uf' } x x' := by
  rw [shrink_eq] at h
  split at h
  · exact absurd h (by simp)
  · have h' := Option.some.inj h
    rw [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have hx0 := valid_find hwf x hx
    obtain ⟨hnd, hlt, hcl⟩ := shrink_kept_facts hwf hx0 keep
    have R := reroute_shrunk hx0.1 (find_leader hwf x hx) hnd hlt hcl hwf hwf'
    refine ⟨R.refines hwf hwf', ?_⟩
    have := EQ.find hwf' (R.valid hx)
    show EQ (shrunk eg (eg.uf.find x) _) x ((shrunk eg (eg.uf.find x) _).uf.find (eg.uf.find x))
    rw [← R.find_eq hwf x hx]
    exact this

theorem cmpl_shrink_directed (hwf: WF eg) {x y: AppliedId} (hx: Valid eg x) (hy: Valid eg y)
    {uf': UnionFind} {x' y': AppliedId} (h: eg.uf.shrink_directed x y = some (uf', x', y'))
    (hwf': WF { eg with uf := uf' }) :
    Refines eg { eg with uf := uf' } ∧ EQ { eg with uf := uf' } x x' ∧ EQ { eg with uf := uf' } y y' := by
  simp only [UnionFind.shrink_directed] at h
  split at h
  · rename_i uf1 x1 hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨R, e⟩ := cmpl_shrink hwf hx hs hwf'
    refine ⟨R, e, ?_⟩
    have hy0 := valid_find hwf y hy
    exact (R y _ (EQ.find hwf hy)).trans hwf' (EQ.find hwf' (R.valid hwf hy0))
  · simp at h

theorem cmpl_shrink_union {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x y: AppliedId} (hx: Valid eg x) (hy: Valid eg y)
    (p: Proof input (I.inst x) (I.inst y)) (shrunk: Bool) :
    Refines eg { eg with uf := (eg.uf.shrink_union x y shrunk).1 } ∧
    EQ { eg with uf := (eg.uf.shrink_union x y shrunk).1 } x (eg.uf.shrink_union x y shrunk).2.1 ∧
    EQ { eg with uf := (eg.uf.shrink_union x y shrunk).1 } y (eg.uf.shrink_union x y shrunk).2.2.1 :=
  match h1 : eg.uf.shrink_directed x y with
  | some (uf1, x1, y1) =>
    let D := sound_shrink_directed I hwf hx hy p h1
    let q := Proof.Trans _ _ _ (Proof.Sym _ _ D.proof) (Proof.Trans _ _ _ p D.proof_y)
    have C := cmpl_shrink_directed hwf hx hy h1 D.wf
    have IH := cmpl_shrink_union (eg := { eg with uf := uf1 }) D.I' D.wf D.valid D.valid_y q true
    by
      rw [shrink_union_eq, h1]
      have hwfR := (sound_shrink_union (eg := { eg with uf := uf1 }) D.I' D.wf D.valid D.valid_y q true).wf
      exact ⟨C.1.trans IH.1, (IH.1 _ _ C.2.1).trans hwfR IH.2.1, (IH.1 _ _ C.2.2).trans hwfR IH.2.2⟩
  | none =>
    match h2 : eg.uf.shrink_directed y x with
    | some (uf1, y1, x1) =>
      let D := sound_shrink_directed I hwf hy hx (Proof.Sym _ _ p) h2
      let q := Proof.Trans _ _ _ (Proof.Sym _ _ D.proof_y) (Proof.Trans _ _ _ p D.proof)
      have C := cmpl_shrink_directed hwf hy hx h2 D.wf
      have IH := cmpl_shrink_union (eg := { eg with uf := uf1 }) D.I' D.wf D.valid_y D.valid q true
      by
        rw [shrink_union_eq, h1, h2]
        have hwfR := (sound_shrink_union (eg := { eg with uf := uf1 }) D.I' D.wf D.valid_y D.valid q true).wf
        exact ⟨C.1.trans IH.1, (IH.1 _ _ C.2.2).trans hwfR IH.2.1, (IH.1 _ _ C.2.1).trans hwfR IH.2.2⟩
    | none => by
      rw [shrink_union_eq, h1, h2]
      exact ⟨Refines.refl eg, EQ.find hwf hx, EQ.find hwf hy⟩
termination_by μ eg
decreasing_by
  · exact MLt.lex D.lt
  · exact MLt.lex D.lt

/-! ## The symmetry case of `union` -/

theorem cmpl_union_sym {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x y: AppliedId}
    (hx: Valid eg x) (hy: Valid eg y) (hid: x.id = y.id) (lx: eg.is_leader x.id)
    (sub1: ∀ s ∈ x.args, s ∈ y.args) (q: Proof input (I.inst x) (I.inst y)) (shrunk: Bool) :
    Refines eg { eg with uf := (union_sym eg.uf x y shrunk).1 } ∧ EQ { eg with uf := (union_sym eg.uf x y shrunk).1 } x y := by
  have hwf' := (sound_union_sym I hwf hx hy hid lx q shrunk).1.wf
  have ly : eg.is_leader y.id := hid ▸ lx
  obtain ⟨p, hp⟩ := perm_between_some (n := eg.arity x.id) hx.2.2 (by rw [hid]; exact hy.2.2) sub1
  have hpm := perm_between_map hp
  have hperm := perm_between_isPerm hp hx.2.1
  have hu : union_sym eg.uf x y shrunk = if (eg.cls x.id).group.perms.contains p then (eg.uf, shrunk) else
      ((set_cls eg x.id { eg.cls x.id with group := add_generator (eg.cls x.id).group p }).uf, true) := by
    simp only [union_sym]; rw [show (eg.uf.classes[x.id]!).arity = eg.arity x.id from rfl, hp]; rfl
  rw [hu] at hwf' ⊢
  split
  · rename_i hc
    refine ⟨Refines.refl eg, ?_⟩
    exact (EQ.canon_iff hwf hx hy (find_of_leader lx) (find_of_leader ly)).mpr
      ⟨hid, p, Std.HashSet.mem_iff_contains.mpr hc, hpm.symm⟩
  · rename_i hc
    rw [ite_eq_right hc] at hwf'
    have hsub : ∀ q ∈ (eg.cls x.id).group.perms, q ∈ (add_generator (eg.cls x.id).group p).perms :=
      fun q hq => mem_add_generator (hwf.group_perm _ hx.1) hperm hq
    have R := reroute_set_group hx.1 lx hsub hwf hwf'
    refine ⟨R.refines hwf hwf', ?_⟩
    have hl' : (set_cls eg x.id { eg.cls x.id with group := add_generator (eg.cls x.id).group p }).is_leader x.id := by
      rw [set_cls_is_leader hx.1, ite_eq_left rfl]; exact lx
    have hpG : p ∈ (add_generator (eg.cls x.id).group p).perms :=
      subset_compose_closure _ (allPerm_insert (hwf.group_perm _ hx.1) hperm) (by simp [Std.HashSet.mem_insert])
    refine (EQ.canon_iff hwf' (R.valid hx) (R.valid hy) (find_of_leader hl') (find_of_leader (hid ▸ hl'))).mpr
      ⟨hid, p, ?_, hpm.symm⟩
    show p ∈ ((set_cls eg x.id { eg.cls x.id with group := add_generator (eg.cls x.id).group p }).cls x.id).group.perms
    rw [set_cls_cls hx.1, ite_eq_left rfl]
    exact hpG

/-! ## The move case of `union` -/

theorem move_fold_facts {uf: UnionFind} {n: ℕ} {b: AppliedId} (hb: b.args.Nodup) :
    (L: List AppliedId) → (g: PermGroup) → AllPerm n g.perms →
    AllPerm n (L.foldl (move_step uf n b) g).perms ∧
    (∀ q ∈ g.perms, q ∈ (L.foldl (move_step uf n b) g).perms) ∧
    ∀ a' ∈ L, ∀ p, perm_between n b (uf.find a') = some p → p ∈ (L.foldl (move_step uf n b) g).perms
  | [], g, hg => ⟨hg, fun _ h => h, by simp⟩
  | a' :: L, g, hg => by
    have hstep : AllPerm n (move_step uf n b g a').perms ∧ (∀ q ∈ g.perms, q ∈ (move_step uf n b g a').perms) ∧
        ∀ p, perm_between n b (uf.find a') = some p → p ∈ (move_step uf n b g a').perms := by
      unfold move_step
      split
      · rename_i p hp
        have hperm := perm_between_isPerm hp hb
        split
        · rename_i hc
          refine ⟨hg, fun _ h => h, fun p' hp' => ?_⟩
          rw [hp] at hp'; cases hp'
          exact Std.HashSet.mem_iff_contains.mpr hc
        · refine ⟨allPerm_add_generator hg hperm, fun q hq => mem_add_generator hg hperm hq, fun p' hp' => ?_⟩
          rw [hp] at hp'; cases hp'
          exact subset_compose_closure _ (allPerm_insert hg hperm) (by simp [Std.HashSet.mem_insert])
      · rename_i hp
        exact ⟨hg, fun _ h => h, fun p hp' => by rw [hp] at hp'; cases hp'⟩
    obtain ⟨h1, h2, h3⟩ := move_fold_facts hb L _ hstep.1
    refine ⟨h1, fun q hq => h2 q (hstep.2.1 q hq), ?_⟩
    intro a'' ha'' p hp
    rcases List.mem_cons.mp ha'' with rfl | ha''
    · exact h2 p (hstep.2.2 p hp)
    · exact h3 a'' ha'' p hp

theorem cmpl_union_move {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {a b: AppliedId}
    (ha: Valid eg a) (hb: Valid eg b) (hlt: b.id < a.id) (la: eg.is_leader a.id) (lb: eg.is_leader b.id)
    (s1: ∀ s ∈ a.args, s ∈ b.args) (s2: ∀ s ∈ b.args, s ∈ a.args)
    (q: Proof input (I.inst a) (I.inst b)) :
    Refines eg { eg with uf := (union_move eg.uf a b).1 } ∧ EQ { eg with uf := (union_move eg.uf a b).1 } a b := by
  have hwfF := (sound_union_move I hwf ha hb hlt la lb s1 s2 q).1.wf
  let l : AppliedId := ⟨b.id, b.args.map (a.args.idxOf ·)⟩
  let ca : Class := { eg.cls a.id with leader := l }
  let eg2 := set_cls eg a.id ca
  have hne : b.id ≠ a.id := Nat.ne_of_lt hlt
  have hlen : a.args.length = b.args.length := length_eq_of_sub ha.2.1 hb.2.1 s1 s2
  have hC2 := set_cls_cls (eg := eg) (c := ca) ha.1
  let cb := eg2.cls b.id
  have hcb : cb = eg.cls b.id := by simp only [cb, eg2, hC2, ite_eq_right (Ne.symm hne)]
  let L := eg2.uf.applied_id_variants a
  let g := L.foldl (move_step eg2.uf cb.arity b) cb.group
  let F := set_cls eg2 b.id { cb with group := g }
  have heq : ({ eg with uf := (union_move eg.uf a b).1 } : SlottedEGraph) = F := rfl
  rw [heq] at hwfF ⊢
  have hnum2 : eg2.num_classes = eg.num_classes := set_cls_num
  have hb2 : b.id < eg2.num_classes := by rw [hnum2]; exact hb.1
  have hCF := set_cls_cls (eg := eg2) (c := { cb with group := g }) hb2
  have hFnum : F.num_classes = eg.num_classes := by simp only [F, set_cls_num, hnum2]
  have hFcls : ∀ j, F.cls j = if b.id = j then { cb with group := g } else if a.id = j then ca else eg.cls j := by
    intro j; rw [hCF, hC2]
  have hFar : ∀ j, F.arity j = eg.arity j := by
    intro j
    simp only [SlottedEGraph.arity, hFcls]
    split
    · subst_vars; simp [hcb]
    · split
      · subst_vars; rfl
      · rfl
  have lbF : F.is_leader b.id := by
    simp only [SlottedEGraph.is_leader, hFcls, hcb]; exact lb
  have hlaF : (F.cls a.id).leader = l := by rw [hFcls, ite_eq_right hne, ite_eq_left rfl]
  have hcbarity : cb.arity = eg.arity b.id := by rw [hcb]; rfl
  have harity : eg.arity b.id = eg.arity a.id := by rw [← hb.2.2, ← ha.2.2, hlen]
  -- the group of `b` grows.
  have hgfacts := move_fold_facts (uf := eg2.uf) (n := cb.arity) hb.2.1 L cb.group
    (by rw [hcbarity, hcb]; exact hwf.group_perm _ hb.1)
  have hvF : ∀ x, Valid eg x → Valid F x := fun x hx => ⟨by rw [hFnum]; exact hx.1, hx.2.1, by rw [hFar]; exact hx.2.2⟩
  -- canonicalizing `a`-applied-ids.
  have hfindF : ∀ w: List Slot, F.uf.find ⟨a.id, w⟩ = apply_uf_entry ⟨a.id, w⟩ l :=
    fun w => find_moved rfl hne lbF hlaF
  have hfind2 : ∀ w: List Slot, eg2.uf.find ⟨a.id, w⟩ = apply_uf_entry ⟨a.id, w⟩ l := by
    intro w
    have lb2 : eg2.is_leader b.id := by
      rw [set_cls_is_leader ha.1, ite_eq_right (Ne.symm hne)]; exact lb
    exact find_moved rfl hne lb2 (by rw [hC2, ite_eq_left rfl])
  have hab : apply_uf_entry a l = b := by
    simp only [apply_uf_entry, l, List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id b.args]
    apply List.map_congr_left
    intro s hs
    have := List.idxOf_lt_length_iff.mpr (s2 s hs)
    simp [List.getElem?_eq_getElem this, List.getElem_idxOf]
  -- every variant of `a` canonicalizes to a variant of `b`.
  have hvar : ∀ p ∈ (eg.cls a.id).group.perms,
      EQ F (apply_uf_entry ⟨a.id, p.map (a.args.getD · 0)⟩ l) b := by
    intro p hp
    have hperm : IsPerm (eg.arity a.id) p := hwf.group_perm _ ha.1 p hp
    let a' : AppliedId := ⟨a.id, p.map (a.args.getD · 0)⟩
    have ha' : a' ∈ L := by
      apply (mem_applied_id_variants_iff (eg := eg2)).mpr
      refine ⟨rfl, p, ?_, rfl⟩
      show p ∈ (eg2.cls a.id).group.perms
      rw [hC2, ite_eq_left rfl]; exact hp
    -- the args of `apply a' l` are a rearrangement of `b.args`.
    have hcont : ∀ s ∈ b.args, s ∈ (eg2.uf.find a').args := by
      intro s hs
      rw [hfind2]
      simp only [apply_uf_entry, l, List.map_map, List.mem_map, Function.comp]
      -- `s = a[p[i]]` for some position `i`, and `i` is the position of `a[i] ∈ b`.
      have hsa := s2 s hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsa
      have hj' : j < eg.arity a.id := ha.2.2 ▸ hj
      obtain ⟨i, hi, hpi⟩ := isPerm_getD_surj hperm hj'
      have hai : i < a.args.length := ha.2.2 ▸ hi
      refine ⟨a.args[i], s1 _ (List.getElem_mem _), ?_⟩
      rw [List.Nodup.idxOf_getElem ha.2.1]
      have hpl : i < p.length := hperm.length ▸ hi
      have hpa : p[i] < a.args.length := by
        have := isPerm_getD_lt hperm hi
        rw [List.getD_eq_getElem _ _ hpl] at this
        rw [ha.2.2]; exact this
      simp [List.getElem?_eq_getElem hpl, ← hpi, List.getElem?_eq_getElem hpa]
    have hlenF : (eg2.uf.find a').args.length = cb.arity := by
      rw [hfind2]; simp [apply_uf_entry, l, hcbarity, hb.2.2]
    obtain ⟨r, hr⟩ := perm_between_some (n := cb.arity) (by rw [hcbarity]; exact hb.2.2) hlenF hcont
    have hrg : r ∈ g.perms := hgfacts.2.2 a' ha' r hr
    have hrm := perm_between_map hr
    rw [hfind2] at hrm
    have v1 : Valid F (apply_uf_entry a' l) := by
      rw [← hfindF]; exact valid_find hwfF _ (hvF _ ⟨ha.1, hperm.variant_nodup ha.2.1 ha.2.2, by simp [hperm.length]⟩)
    refine (EQ.canon_iff hwfF v1 (hvF b hb) (find_of_leader lbF) (find_of_leader lbF)).mpr ⟨rfl, ?_⟩
    have : F.cls (apply_uf_entry a' l).id = { cb with group := g } := by
      simp only [apply_uf_entry, l]; rw [hFcls, ite_eq_left rfl]
    rw [this]
    exact GVariant.symm (n := cb.arity) (fun p hp => hwfF.group_perm b.id (by rw [hFnum]; exact hb.1) p (by
        rw [hFcls, ite_eq_left rfl]; exact hp) |> fun h => by rw [hFar, ← hcbarity] at h; exact h)
      (by have := hwfF.group_id b.id (by rw [hFnum]; exact hb.1); rw [hFcls, ite_eq_left rfl, hFar, ← hcbarity] at this; exact this)
      (fun x hx y hy => by
        have := hwfF.group_closed b.id (by rw [hFnum]; exact hb.1) x (by rw [hFcls, ite_eq_left rfl]; exact hx) y
          (by rw [hFcls, ite_eq_left rfl]; exact hy)
        rw [hFcls, ite_eq_left rfl] at this; exact this)
      (by simp [apply_uf_entry, l, hcbarity, hb.2.2]) ⟨r, hrg, hrm.symm⟩
  -- `a ~ b`
  have hEab : EQ F a b := by
    have e := EQ.find hwfF (hvF a ha)
    have : F.uf.find a = b := by
      have := hfindF a.args
      rw [show (⟨a.id, a.args⟩ : AppliedId) = a from rfl] at this
      rw [this, hab]
    rwa [this] at e
  refine ⟨Reroute.refines ⟨by rw [hFnum], fun j _ => hFar j, ?_, ?_⟩ hwf hwfF, hEab⟩
  · intro j _ hj
    rw [hFcls, ite_eq_right (by rintro rfl; exact hj lb), ite_eq_right (by rintro rfl; exact hj la)]
  · intro j hj hlj
    by_cases hja : j = a.id
    · subst hja
      intro p hp u hu hlenu
      have hperm : IsPerm (eg.arity a.id) p := hwf.group_perm _ ha.1 p hp
      let f : Slot → Slot := fun s => u.getD (a.args.idxOf s) 0
      have hf_inj : ∀ s ∈ a.args, ∀ t ∈ a.args, f s = f t → s = t := by
        intro s hs t ht h
        have h1 := List.idxOf_lt_length_iff.mpr hs
        have h2 := List.idxOf_lt_length_iff.mpr ht
        have := getD_inj_lt hu _ _ (by rw [hlenu, ← ha.2.2]; exact h1) (by rw [hlenu, ← ha.2.2]; exact h2) h
        exact (List.idxOf_inj hs).mp this
      have hfa : a.args.map f = u := by
        apply List.ext_getElem (by simp [hlenu, ha.2.2])
        intro i h1 h2
        simp only [List.getElem_map, f, List.Nodup.idxOf_getElem ha.2.1]
        simp [List.getElem?_eq_getElem h2]
      have hfp : (p.map (a.args.getD · 0)).map f = p.map (u.getD · 0) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro i hi
        have hi' : i < a.args.length := ha.2.2 ▸ hperm.lt hi
        simp [f, List.getElem?_eq_getElem hi', List.Nodup.idxOf_getElem ha.2.1]
      have hl_lt : ∀ w: List Slot, w.length = a.args.length → ∀ j ∈ l.args, j < w.length := by
        intro w hw j hj
        simp only [l, List.mem_map] at hj
        obtain ⟨s, hs, rfl⟩ := hj
        rw [hw]; exact List.idxOf_lt_length_iff.mpr (s2 s hs)
      have hargs_sub : ∀ w: List Slot, (∀ s ∈ w, s ∈ a.args) → w.length = a.args.length →
          ∀ s ∈ (apply_uf_entry ⟨a.id, w⟩ l).args, s ∈ a.args := by
        intro w hw hwl s hs
        simp only [apply_uf_entry, List.mem_map] at hs
        obtain ⟨j, hj, rfl⟩ := hs
        have := hl_lt w hwl j hj
        exact hw _ (by simp [List.getElem?_eq_getElem this, List.getElem_mem])
      have hpa_sub : ∀ s ∈ p.map (a.args.getD · 0), s ∈ a.args := by
        intro s hs
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
        have hi' : i < a.args.length := ha.2.2 ▸ hperm.lt hi
        simp [List.getElem?_eq_getElem hi', List.getElem_mem]
      have hplen : (p.map (a.args.getD · 0)).length = a.args.length := by simp [hperm.length, ha.2.2]
      have E1 : EQ F (apply_uf_entry ⟨a.id, p.map (a.args.getD · 0)⟩ l) (apply_uf_entry a l) := by
        rw [hab]; exact hvar p hp
      have E2 := E1.map_slots' hwfF f
        (E1.1.2.1.map_on (fun s hs t ht h => hf_inj s (hargs_sub _ hpa_sub hplen s hs) t
          (hargs_sub _ hpa_sub hplen t ht) h))
        (E1.2.1.2.1.map_on (fun s hs t ht h => hf_inj s (hargs_sub _ (fun _ h => h) rfl s hs) t
          (hargs_sub _ (fun _ h => h) rfl t ht) h))
      rw [← apply_uf_entry_map_slots f (hl_lt _ hplen), ← apply_uf_entry_map_slots f (hl_lt _ rfl)] at E2
      simp only [AppliedId.map_slots, hfp] at E2
      rw [show (⟨a.id, a.args.map f⟩ : AppliedId) = ⟨a.id, u⟩ by rw [hfa]] at E2
      -- go back from the canonical forms.
      have v1 : Valid F ⟨a.id, p.map (u.getD · 0)⟩ :=
        hvF _ ⟨ha.1, hperm.variant_nodup hu hlenu, by simp [hperm.length]⟩
      have v2 : Valid F ⟨a.id, u⟩ := hvF _ ⟨ha.1, hu, hlenu⟩
      have f1 := EQ.find hwfF v1
      have f2 := EQ.find hwfF v2
      rw [hfindF] at f1 f2
      exact (f1.trans hwfF E2).trans hwfF (f2.symm hwfF)
    · by_cases hjb : j = b.id
      · subst hjb
        apply transfer_of_leader hwf hwfF hj (by rw [hFnum]; exact hj) lbF (hFar _)
        intro p hp
        rw [hFcls, ite_eq_left rfl]
        exact hgfacts.2.1 p (by rw [hcb]; exact hp)
      · apply transfer_of_leader hwf hwfF hj (by rw [hFnum]; exact hj) ?_ (hFar _)
        · intro p hp
          rw [hFcls, ite_eq_right (Ne.symm hjb), ite_eq_right (Ne.symm hja)]; exact hp
        · simp only [SlottedEGraph.is_leader, hFcls, ite_eq_right (Ne.symm hjb), ite_eq_right (Ne.symm hja)]; exact hlj

/-! ## `union` -/

theorem cmpl_union {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x y: AppliedId}
    (hx: Valid eg x) (hy: Valid eg y) (p: Proof input (I.inst x) (I.inst y)) :
    Refines eg { eg with uf := (eg.uf.union x y).1 } ∧ EQ { eg with uf := (eg.uf.union x y).1 } x y ∧
    ((eg.uf.union x y).2 = false → (eg.uf.union x y).1 = eg.uf) := by
  have hmeas := (sound_union I hwf hx hy p).meas
  have hwfF := (sound_union I hwf hx hy p).wf
  refine ⟨?_, ?_, fun h => by rcases hmeas with ⟨_, h1⟩ | ⟨h1, _⟩; exact h1; rw [h] at h1; cases h1⟩
  all_goals
    let R := sound_shrink_union I hwf hx hy p false
    let r := eg.uf.shrink_union x y false
    let eg1 : SlottedEGraph := { eg with uf := r.1 }
    have C := cmpl_shrink_union I hwf hx hy p false
    let q : Proof input (R.I'.inst r.2.1) (R.I'.inst r.2.2.1) :=
      Proof.Trans _ _ _ (Proof.Sym _ _ R.px) (Proof.Trans _ _ _ p R.py)
    clear hwfF
    rw [union_eq]
    dsimp only
    split
    · rename_i hid
      have S := cmpl_union_sym (eg := eg1) R.I' R.wf R.vx R.vy hid R.lx R.sub1 q r.2.2.2
      have hwfF := (sound_union_sym (eg := eg1) R.I' R.wf R.vx R.vy hid R.lx q r.2.2.2).1.wf
      first
      | exact C.1.trans S.1
      | exact ((S.1 _ _ C.2.1).trans hwfF S.2).trans hwfF ((S.1 _ _ C.2.2).symm hwfF)
    · split
      · rename_i hid hlt
        have M := cmpl_union_move (eg := eg1) R.I' R.wf R.vy R.vx hlt R.ly R.lx R.sub2 R.sub1 (Proof.Sym _ _ q)
        have hwfF := (sound_union_move (eg := eg1) R.I' R.wf R.vy R.vx hlt R.ly R.lx R.sub2 R.sub1 (Proof.Sym _ _ q)).1.wf
        first
        | exact C.1.trans M.1
        | exact ((M.1 _ _ C.2.1).trans hwfF (M.2.symm hwfF)).trans hwfF ((M.1 _ _ C.2.2).symm hwfF)
      · rename_i hid hlt
        have hlt' := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hid)
        have M := cmpl_union_move (eg := eg1) R.I' R.wf R.vx R.vy hlt' R.lx R.ly R.sub1 R.sub2 q
        have hwfF := (sound_union_move (eg := eg1) R.I' R.wf R.vx R.vy hlt' R.lx R.ly R.sub1 R.sub2 q).1.wf
        first
        | exact C.1.trans M.1
        | exact ((M.1 _ _ C.2.1).trans hwfF M.2).trans hwfF ((M.1 _ _ C.2.2).symm hwfF)

/-! ## `union_all` -/

theorem ua_fold_flag : (L: List (AppliedId × AppliedId)) → (st: SlottedEGraph × Bool) →
    (L.foldl ua_step st).2 = false → st.2 = false
  | [], _, h => h
  | e :: L, st, h => by
    have := ua_fold_flag L (ua_step st e) h
    simp only [ua_step, Bool.or_eq_false_iff] at this
    exact this.1

theorem cmpl_ua_fold {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {L0: List (AppliedId × AppliedId)}
    (lv: ∀ e ∈ L0, Valid eg e.1 ∧ Valid eg e.2) (lp: ∀ e ∈ L0, Proof input (I.inst e.1) (I.inst e.2)) :
    (L: List (AppliedId × AppliedId)) → (∀ e ∈ L, e ∈ L0) → {st: SlottedEGraph × Bool} → UAInv I st →
    Refines st.1 (L.foldl ua_step st).1 ∧ (∀ e ∈ L, EQ (L.foldl ua_step st).1 e.1 e.2) ∧
    ((L.foldl ua_step st).2 = false → (L.foldl ua_step st).1 = st.1)
  | [], _, _, _ => ⟨Refines.refl _, by simp, fun _ => rfl⟩
  | e :: L, hL, st, S => by
    have he := hL e List.mem_cons_self
    have hx := S.mono _ (lv e he).1
    have hy := S.mono _ (lv e he).2
    let p : Proof input (S.I'.inst e.1) (S.I'.inst e.2) := by
      rw [S.ext.inst_eq (lv e he).1, S.ext.inst_eq (lv e he).2]; exact lp e he
    have C := cmpl_union S.I' S.wf hx hy p
    let S' : UAInv I (ua_step st e) := ua_fold I hwf lv lp [e] (fun e' h => by
      rw [List.mem_singleton] at h; rw [h]; exact he) S
    have IH := cmpl_ua_fold I hwf lv lp L (fun e' h => hL e' (List.mem_cons_of_mem _ h)) S'
    have hwfF := (ua_fold I hwf lv lp L (fun e' h => hL e' (List.mem_cons_of_mem _ h)) S').wf
    simp only [List.foldl_cons]
    refine ⟨C.1.trans IH.1, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact IH.1 _ _ C.2.1
      · exact IH.2.1 e' he'
    · intro hd
      rw [IH.2.2 hd]
      have hfl := ua_fold_flag L (ua_step st e) hd
      simp only [ua_step, Bool.or_eq_false_iff] at hfl
      show ({ st.1 with uf := (st.1.uf.union e.1 e.2).1 } : SlottedEGraph) = st.1
      rw [C.2.2 hfl.2]

end Slotted
