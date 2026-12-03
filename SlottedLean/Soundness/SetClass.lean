module

public import SlottedLean.Soundness.ShrinkUnion

@[expose] public section

/-! Changing the leader or the group of a single e-class. -/

namespace Slotted

variable {input: Input}

def set_cls (eg: SlottedEGraph) (i: Id) (c: Class) : SlottedEGraph :=
  { eg with uf := ⟨eg.uf.classes.set i c⟩ }

section
variable {eg: SlottedEGraph} {i: Id} {c: Class}

theorem set_cls_num : (set_cls eg i c).num_classes = eg.num_classes := by
  simp [set_cls, SlottedEGraph.num_classes]

theorem set_cls_hashcons : (set_cls eg i c).hashcons = eg.hashcons := rfl

theorem set_cls_cls (hi: i < eg.num_classes) (j: Id) :
    (set_cls eg i c).cls j = if i = j then c else eg.cls j := by
  simp only [set_cls, SlottedEGraph.cls]
  exact getElem!_set_cls _ _ _ _ hi

theorem set_cls_arity (hi: i < eg.num_classes) (hc: c.arity = eg.arity i) (j: Id) :
    (set_cls eg i c).arity j = eg.arity j := by
  simp only [SlottedEGraph.arity, set_cls_cls hi]
  split
  · subst_vars; exact hc
  · rfl

theorem valid_set_cls (hi: i < eg.num_classes) (hc: c.arity = eg.arity i) {x: AppliedId} (hx: Valid eg x) :
    Valid (set_cls eg i c) x :=
  ⟨by rw [set_cls_num]; exact hx.1, hx.2.1, by rw [set_cls_arity hi hc]; exact hx.2.2⟩

theorem set_cls_is_leader (hi: i < eg.num_classes) (j: Id) :
    (set_cls eg i c).is_leader j ↔ if i = j then c.leader.id = j else eg.is_leader j := by
  simp only [SlottedEGraph.is_leader, set_cls_cls hi]
  split <;> rfl

-- Keeping the leader and the arity keeps the first two components of the measure.
theorem μ_set_same (hi: i < eg.num_classes) (hl: c.leader.id = (eg.cls i).leader.id) (ha: c.arity = eg.arity i) :
    μ1 (set_cls eg i c) = μ1 eg ∧ μ2 (set_cls eg i c) = μ2 eg := by
  have hlead : ∀ j, (set_cls eg i c).is_leader j ↔ eg.is_leader j := by
    intro j
    rw [set_cls_is_leader hi]
    split
    · subst_vars; rw [hl]; rfl
    · rfl
  constructor
  · unfold μ1; rw [set_cls_num]
    exact Finset.sum_congr rfl (fun j _ => by simp only [hlead])
  · unfold μ2; rw [set_cls_num]
    exact Finset.sum_congr rfl (fun j _ => by simp only [hlead, set_cls_arity hi ha])

-- Making a leader point elsewhere removes a leader.
theorem μ1_set_unleader (hi: i < eg.num_classes) (hlead: eg.is_leader i) (hl: c.leader.id ≠ i) :
    μ1 (set_cls eg i c) + 1 = μ1 eg := by
  have e := sum_update hi (f := fun j => if eg.is_leader j then 1 else 0)
    (g := fun j => if (set_cls eg i c).is_leader j then 1 else 0)
    (fun j _ hne => by simp only [set_cls_is_leader hi, Ne.symm hne, ite_false])
  have h1 : ¬ (set_cls eg i c).is_leader i := by
    rw [set_cls_is_leader hi, ite_eq_left rfl]; exact hl
  simp only [h1, hlead, ite_true, ite_false] at e
  unfold μ1; rw [set_cls_num]; omega

end

/-! ## Changing the group -/

def GroupOK.of_inv {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {i: Id} (hi: i < eg.num_classes) :
    GroupOK input (I.rep i) (eg.arity i) (eg.cls i).group where
  syms := fun p hp => I.group i hi p hp
  perm := hwf.group_perm i hi
  id := hwf.group_id i hi
  closed := hwf.group_closed i hi

def GroupOK.add {rep: Term} {n: ℕ} {g: PermGroup} {p: Perm} (G: GroupOK input rep n g) (hp: IsPerm n p)
    (S: Sym input rep n p) : GroupOK input rep n (add_generator g p) where
  syms := syms_add_generator G.perm hp S G.syms
  perm := allPerm_add_generator G.perm hp
  id := mem_add_generator G.perm hp G.id
  closed := closed_compose_closure _ (allPerm_insert G.perm hp)

section
variable {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {i: Id} (hi: i < eg.num_classes) {g: PermGroup}

def sound_set_group (G: GroupOK input (I.rep i) (eg.arity i) g) :
    SoundInv input (set_cls eg i { eg.cls i with group := g }) where
  rep := I.rep
  irrelevant := fun j hj m m' hm =>
    I.irrelevant j (by rwa [set_cls_num] at hj) m m' (fun k hk => hm k (by rwa [set_cls_arity (c := { eg.cls i with group := g }) hi rfl]))
  leader := fun j hj args hargs hlen => by
    have hj' : j < eg.num_classes := by rwa [set_cls_num] at hj
    have hl : ((set_cls eg i { eg.cls i with group := g }).cls j).leader = (eg.cls j).leader := by
      rw [set_cls_cls hi]; split
      · subst_vars; rfl
      · rfl
    rw [hl]
    exact I.leader j hj' args hargs (by rwa [set_cls_arity (c := { eg.cls i with group := g }) hi rfl] at hlen)
  group := fun j hj p hp args hargs hlen => by
    have hj' : j < eg.num_classes := by rwa [set_cls_num] at hj
    rw [set_cls_arity (c := { eg.cls i with group := g }) hi rfl] at hlen
    rw [set_cls_cls hi] at hp
    split at hp
    · subst_vars; exact G.syms p hp args hargs hlen
    · exact I.group j hj' p hp args hargs hlen
  hashcons := fun n x h => I.hashcons n x h

include hwf hi in
theorem wf_set_group (hperm: AllPerm (eg.arity i) g.perms) (hid: List.range (eg.arity i) ∈ g.perms)
    (hclosed: ∀ a ∈ g.perms, ∀ b ∈ g.perms, compose a b ∈ g.perms) :
    WF (set_cls eg i { eg.cls i with group := g }) := by
  have hN : (set_cls eg i { eg.cls i with group := g }).num_classes = eg.num_classes := set_cls_num
  have hA := set_cls_arity (c := { eg.cls i with group := g }) hi rfl
  have hC := set_cls_cls (c := { eg.cls i with group := g }) hi
  have hL : ∀ j, ((set_cls eg i { eg.cls i with group := g }).cls j).leader = (eg.cls j).leader := by
    intro j; rw [hC]; split
    · subst_vars; rfl
    · rfl
  constructor
  · intro j hj
    rw [hN] at hj
    dsimp only
    simp only [hL, hA, hN]
    exact hwf.leader_valid j hj
  · intro j hj
    rw [hN] at hj
    simp only [hL, hA]
    exact hwf.leader_self j hj
  · intro j hj
    rw [hN] at hj
    dsimp only
    simp only [hL, hA]
    exact hwf.leader_decreasing j hj
  · intro j hj p hp
    rw [hN] at hj
    rw [hA]
    rw [hC] at hp
    split at hp
    · subst_vars; exact hperm p hp
    · exact hwf.group_perm j hj p hp
  · intro j hj
    rw [hN] at hj
    rw [hA, hC]
    split
    · subst_vars; exact hid
    · exact hwf.group_id j hj
  · intro j hj
    rw [hN] at hj
    rw [hC]
    split
    · subst_vars; exact hclosed
    · exact hwf.group_closed j hj
  · intro n x h
    obtain ⟨hx, hc⟩ := hwf.hashcons_valid n x h
    exact ⟨valid_set_cls (c := { eg.cls i with group := g }) hi rfl hx, fun c h' => valid_set_cls (c := { eg.cls i with group := g }) hi rfl (hc c h')⟩
  · intro n x h
    exact hwf.hashcons_slots n x h

include hi in
-- A strictly larger group of a leader decreases the measure.
theorem μ_set_group_lt (hlead: eg.is_leader i) (hsub: ∀ q ∈ (eg.cls i).group.perms, q ∈ g.perms)
    {p: Perm} (hp: p ∈ g.perms) (hnp: p ∉ (eg.cls i).group.perms) (hall: AllPerm (eg.arity i) g.perms) :
    MLt (μ (set_cls eg i { eg.cls i with group := g })) (μ eg) := by
  obtain ⟨e1, e2⟩ := μ_set_same (c := { eg.cls i with group := g }) hi rfl rfl
  have hsize : (eg.cls i).group.perms.size < g.perms.size := by
    by_contra h
    exact hnp (subset_of_size_le hsub (by omega) p hp)
  have hbound : g.perms.size ≤ (eg.arity i).factorial := by
    have := size_le_of_allPerm hall
    simpa [List.length_permutations] using this
  have hA := set_cls_arity (c := { eg.cls i with group := g }) hi rfl
  have hC := set_cls_cls (c := { eg.cls i with group := g }) hi
  have hlead' : ∀ j, (set_cls eg i { eg.cls i with group := g }).is_leader j ↔ eg.is_leader j := by
    intro j
    rw [set_cls_is_leader hi]
    split
    · subst_vars; rfl
    · rfl
  have e := sum_update hi
    (f := fun j => if eg.is_leader j then (eg.arity j).factorial - (eg.cls j).group.perms.size else 0)
    (g := fun j => if (set_cls eg i { eg.cls i with group := g }).is_leader j then
      ((set_cls eg i { eg.cls i with group := g }).arity j).factorial -
        ((set_cls eg i { eg.cls i with group := g }).cls j).group.perms.size else 0)
    (fun j _ hne => by simp only [hlead', hA, hC, Ne.symm hne, ite_false])
  have hci : ((set_cls eg i { eg.cls i with group := g }).cls i).group.perms = g.perms := by
    rw [hC, ite_eq_left rfl]
  simp only [hlead', hlead, hA, hci, ite_true] at e
  unfold MLt μ
  right
  refine ⟨e1, Or.inr ⟨e2, ?_⟩⟩
  unfold μ3
  rw [set_cls_num]
  simp only [hlead']
  simp only [hA]
  omega

end

/-! ## Changing the leader -/

section
variable {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {i: Id} (hi: i < eg.num_classes) {l: AppliedId}
  (hl1: l.id < eg.num_classes)

def sound_set_leader
    (P: ∀ args: List Slot, args.Nodup → args.length = eg.arity i →
      Proof input (inst (I.rep i) args) (inst (I.rep l.id) (apply_uf_entry ⟨i, args⟩ l).args)) :
    SoundInv input (set_cls eg i { eg.cls i with leader := l }) where
  rep := I.rep
  irrelevant := fun j hj m m' hm =>
    I.irrelevant j (by rwa [set_cls_num] at hj) m m' (fun k hk => hm k (by rwa [set_cls_arity (c := { eg.cls i with leader := l }) hi rfl]))
  leader := fun j hj args hargs hlen => by
    have hj' : j < eg.num_classes := by rwa [set_cls_num] at hj
    rw [set_cls_arity (c := { eg.cls i with leader := l }) hi rfl] at hlen
    rw [set_cls_cls hi]
    split
    · subst_vars; exact P args hargs hlen
    · exact I.leader j hj' args hargs hlen
  group := fun j hj p hp args hargs hlen => by
    have hj' : j < eg.num_classes := by rwa [set_cls_num] at hj
    rw [set_cls_arity (c := { eg.cls i with leader := l }) hi rfl] at hlen
    have hg : ((set_cls eg i { eg.cls i with leader := l }).cls j).group = (eg.cls j).group := by
      rw [set_cls_cls hi]; split
      · subst_vars; rfl
      · rfl
    rw [hg] at hp
    exact I.group j hj' p hp args hargs hlen
  hashcons := fun n x h => I.hashcons n x h

include hwf hi hl1 in
theorem wf_set_leader (hl2: l.args.Nodup) (hl3: l.args.length = eg.arity l.id) (hl4: ∀ j ∈ l.args, j < eg.arity i)
    (hl5: l.id ≠ i) (hl6: eg.arity l.id < eg.arity i ∨ (eg.arity l.id = eg.arity i ∧ l.id < i)) :
    WF (set_cls eg i { eg.cls i with leader := l }) := by
  have hN : (set_cls eg i { eg.cls i with leader := l }).num_classes = eg.num_classes := set_cls_num
  have hA := set_cls_arity (c := { eg.cls i with leader := l }) hi rfl
  have hC := set_cls_cls (c := { eg.cls i with leader := l }) hi
  have hG : ∀ j, ((set_cls eg i { eg.cls i with leader := l }).cls j).group = (eg.cls j).group := by
    intro j; rw [hC]; split
    · subst_vars; rfl
    · rfl
  constructor
  · intro j hj
    rw [hN] at hj
    dsimp only
    simp only [hA, hN, hC]
    split
    · subst_vars; exact ⟨hl1, hl2, hl3, hl4⟩
    · exact hwf.leader_valid j hj
  · intro j hj
    rw [hN] at hj
    simp only [hA, hC]
    split
    · subst_vars; intro h; exact absurd h hl5
    · exact hwf.leader_self j hj
  · intro j hj
    rw [hN] at hj
    dsimp only
    simp only [hA, hC]
    split
    · subst_vars; intro _; exact hl6
    · exact hwf.leader_decreasing j hj
  · intro j hj p hp
    rw [hN] at hj
    rw [hA]; rw [hG] at hp
    exact hwf.group_perm j hj p hp
  · intro j hj
    rw [hN] at hj
    rw [hA, hG]
    exact hwf.group_id j hj
  · intro j hj
    rw [hN] at hj
    rw [hG]
    exact hwf.group_closed j hj
  · intro n x h
    obtain ⟨hx, hc⟩ := hwf.hashcons_valid n x h
    exact ⟨valid_set_cls (c := { eg.cls i with leader := l }) hi rfl hx, fun c h' => valid_set_cls (c := { eg.cls i with leader := l }) hi rfl (hc c h')⟩
  · intro n x h
    exact hwf.hashcons_slots n x h

end

end Slotted
