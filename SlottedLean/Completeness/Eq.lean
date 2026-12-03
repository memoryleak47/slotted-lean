module

public import SlottedLean.Completeness.Defs

@[expose] public section

/-! `EQ` is an equivalence relation on valid applied-ids, which is invariant under renaming. -/

namespace Slotted

variable {eg: SlottedEGraph}

/-! ## `find` commutes with renaming -/

theorem apply_uf_entry_map_slots (f: Slot → Slot) {x l: AppliedId} (hl: ∀ j ∈ l.args, j < x.args.length) :
    apply_uf_entry (x.map_slots f) l = (apply_uf_entry x l).map_slots f := by
  simp only [apply_uf_entry, AppliedId.map_slots, List.map_map, AppliedId.mk.injEq, true_and]
  apply List.map_congr_left
  intro j hj
  have := hl j hj
  simp [List.getElem?_eq_getElem this]

theorem find_map_slots (hwf: WF eg) (f: Slot → Slot) (x: AppliedId) (hx: Valid eg x) :
    eg.uf.find (x.map_slots f) = (eg.uf.find x).map_slots f := by
  by_cases h : x.id = (eg.cls x.id).leader.id
  · rw [find_self h, find_self (x := x.map_slots f) h]
  · rw [find_step h, find_step (x := x.map_slots f) h]
    have hl : ∀ j ∈ (eg.cls x.id).leader.args, j < x.args.length := by
      intro j hj
      rw [hx.2.2]; exact (hwf.leader_valid x.id hx.1).2.2.2 j hj
    show eg.uf.find (apply_uf_entry (x.map_slots f) (eg.cls x.id).leader) = _
    rw [apply_uf_entry_map_slots f hl]
    exact find_map_slots hwf f _ (valid_apply_uf_entry hwf hx)
termination_by (eg.arity x.id, x.id)
decreasing_by exact find_step_decreasing hwf hx h

theorem find_find (hwf: WF eg) (x: AppliedId) (hx: Valid eg x) : eg.uf.find (eg.uf.find x) = eg.uf.find x :=
  find_self (find_leader hwf x hx).symm

-- `find` only keeps (some of) the slots.
theorem find_args_sub (hwf: WF eg) (x: AppliedId) (hx: Valid eg x) : ∀ s ∈ (eg.uf.find x).args, s ∈ x.args := by
  by_cases h : x.id = (eg.cls x.id).leader.id
  · rw [find_self h]; exact fun s hs => hs
  · rw [find_step h]
    intro s hs
    have := find_args_sub hwf _ (valid_apply_uf_entry hwf hx) s hs
    simp only [apply_uf_entry, List.mem_map] at this
    obtain ⟨j, hj, rfl⟩ := this
    have hlt : j < x.args.length := by
      rw [hx.2.2]; exact (hwf.leader_valid x.id hx.1).2.2.2 j hj
    simp [List.getElem?_eq_getElem hlt]
termination_by (eg.arity x.id, x.id)
decreasing_by exact find_step_decreasing hwf hx h

/-! ## Characterizing `is_eq` -/

-- `a` is a variant of `b` w.r.t. the group `g`.
def GVariant (g: PermGroup) (a b: List Slot) : Prop := ∃ p ∈ g.perms, a = p.map (b.getD · 0)

theorem perm_between_of_variant {n: ℕ} {p: Perm} (hp: IsPerm n p) {a b: List Slot} (hb: b.Nodup)
    (ha: a.length = n) (hbl: b.length = n) (h: a = p.map (b.getD · 0)) : perm_between n ⟨i, a⟩ ⟨j, b⟩ = some p := by
  unfold perm_between
  have hall : a.all (b.contains ·) = true := by
    rw [List.all_eq_true]
    intro s hs
    rw [h] at hs
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
    have : k < b.length := hbl ▸ hp.lt hk
    simp [List.getElem?_eq_getElem this, List.getElem_mem]
  rw [ite_eq_left ⟨ha, hbl, hall⟩]
  simp only [Option.some.injEq]
  rw [h, List.map_map]
  conv => rhs; rw [← List.map_id p]
  apply List.map_congr_left
  intro k hk
  have : k < b.length := hbl ▸ hp.lt hk
  simp [List.getElem?_eq_getElem this, List.Nodup.idxOf_getElem hb]

theorem is_eq_iff (hwf: WF eg) {x y: AppliedId} (hx: Valid eg x) (hy: Valid eg y) :
    is_eq eg x y = true ↔ (eg.uf.find x).id = (eg.uf.find y).id ∧
      GVariant (eg.cls (eg.uf.find x).id).group (eg.uf.find x).args (eg.uf.find y).args := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (is_eq_perm h)
    obtain ⟨hid, hmem⟩ := is_eq_spec hp h
    exact ⟨hid, p, hmem, (perm_between_map hp).symm⟩
  · rintro ⟨hid, p, hp, hv⟩
    have vx := valid_find hwf x hx
    have vy := valid_find hwf y hy
    have hperm : IsPerm (eg.arity (eg.uf.find x).id) p := hwf.group_perm _ vx.1 p hp
    have hpb : perm_between (eg.arity (eg.uf.find x).id) (eg.uf.find x) (eg.uf.find y) = some p :=
      perm_between_of_variant hperm vy.2.1 vx.2.2 (hid ▸ vy.2.2) hv
    simp only [is_eq, UnionFind.is_eq]
    rw [ite_eq_right (by simpa using hid)]
    simp only [SlottedEGraph.arity, SlottedEGraph.cls] at hpb
    rw [hpb]
    exact Std.HashSet.mem_iff_contains.mp hp

theorem EQ.iff (hwf: WF eg) {x y: AppliedId} : EQ eg x y ↔ Valid eg x ∧ Valid eg y ∧
    (eg.uf.find x).id = (eg.uf.find y).id ∧
    GVariant (eg.cls (eg.uf.find x).id).group (eg.uf.find x).args (eg.uf.find y).args := by
  constructor
  · rintro ⟨hx, hy, h⟩; exact ⟨hx, hy, (is_eq_iff hwf hx hy).mp h⟩
  · rintro ⟨hx, hy, h⟩; exact ⟨hx, hy, (is_eq_iff hwf hx hy).mpr h⟩

/-! ## Inverses in finite permutation groups -/

theorem compose_inj {n: ℕ} {p a b: Perm} (hp: IsPerm n p) (ha: IsPerm n a) (hb: IsPerm n b)
    (h: compose p a = compose p b) : a = b := by
  simp only [compose] at h
  apply List.ext_getElem (by rw [ha.length, hb.length])
  intro i h1 h2
  have e := congrArg (·[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some,
    Option.some.injEq] at e
  have l1 : a[i] < p.length := hp.length ▸ ha.lt (List.getElem_mem h1)
  have l2 : b[i] < p.length := hp.length ▸ hb.lt (List.getElem_mem h2)
  simp only [List.getD_eq_getElem _ _ l1, List.getD_eq_getElem _ _ l2] at e
  exact ((hp.nodup_iff.mpr List.nodup_range).getElem_inj_iff).mp e

-- In a finite group of permutations, each element has a right inverse.
theorem exists_inverse {n: ℕ} {g: PermGroup} (hperm: ∀ p ∈ g.perms, IsPerm n p) (hid: List.range n ∈ g.perms)
    (hcl: ∀ a ∈ g.perms, ∀ b ∈ g.perms, compose a b ∈ g.perms) {p: Perm} (hp: p ∈ g.perms) :
    ∃ q ∈ g.perms, compose p q = List.range n := by
  classical
  let S : Finset Perm := g.perms.toList.toFinset
  have hS : ∀ q, q ∈ S ↔ q ∈ g.perms := by intro q; simp [S, Std.HashSet.mem_toList]
  have := Finset.surj_on_of_inj_on_of_card_le (s := S) (t := S) (fun q _ => compose p q)
    (fun q hq => (hS _).mpr (hcl p hp q ((hS q).mp hq)))
    (fun a b ha hb h => compose_inj (hperm p hp) (hperm a ((hS a).mp ha)) (hperm b ((hS b).mp hb)) h)
    le_rfl (List.range n) ((hS _).mpr hid)
  obtain ⟨q, hq, e⟩ := this
  exact ⟨q, (hS q).mp hq, e.symm⟩

/-! ## `EQ` is an equivalence relation -/

theorem GVariant.refl {g: PermGroup} {n: ℕ} (hid: List.range n ∈ g.perms) {a: List Slot} (ha: a.length = n) :
    GVariant g a a := ⟨List.range n, hid, (range_map_getD ha).symm⟩

theorem GVariant.symm {g: PermGroup} {n: ℕ} (hperm: ∀ p ∈ g.perms, IsPerm n p) (hid: List.range n ∈ g.perms)
    (hcl: ∀ a ∈ g.perms, ∀ b ∈ g.perms, compose a b ∈ g.perms) {a b: List Slot} (hb: b.length = n)
    (h: GVariant g a b) : GVariant g b a := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, e⟩ := exists_inverse hperm hid hcl hp
  refine ⟨q, hq, ?_⟩
  rw [← compose_variant (hperm p hp) (hperm q hq), e, range_map_getD hb]

theorem GVariant.trans {g: PermGroup} {n: ℕ} (hperm: ∀ p ∈ g.perms, IsPerm n p)
    (hcl: ∀ a ∈ g.perms, ∀ b ∈ g.perms, compose a b ∈ g.perms) {a b c: List Slot}
    (h1: GVariant g a b) (h2: GVariant g b c) : GVariant g a c := by
  obtain ⟨p, hp, rfl⟩ := h1
  obtain ⟨q, hq, rfl⟩ := h2
  exact ⟨compose q p, hcl q hq p hp, (compose_variant (hperm q hq) (hperm p hp) c).symm⟩

theorem EQ.valid_left {x y: AppliedId} (h: EQ eg x y) : Valid eg x := h.1
theorem EQ.valid_right {x y: AppliedId} (h: EQ eg x y) : Valid eg y := h.2.1

theorem EQ.refl (hwf: WF eg) {x: AppliedId} (hx: Valid eg x) : EQ eg x x := by
  have v := valid_find hwf x hx
  exact (EQ.iff hwf).mpr ⟨hx, hx, rfl, GVariant.refl (hwf.group_id _ v.1) v.2.2⟩

theorem EQ.symm (hwf: WF eg) {x y: AppliedId} (h: EQ eg x y) : EQ eg y x := by
  obtain ⟨hx, hy, hid, hv⟩ := (EQ.iff hwf).mp h
  have v := valid_find hwf x hx
  have vy := valid_find hwf y hy
  refine (EQ.iff hwf).mpr ⟨hy, hx, hid.symm, ?_⟩
  rw [← hid]
  exact hv.symm (hwf.group_perm _ v.1) (hwf.group_id _ v.1) (hwf.group_closed _ v.1) (hid ▸ vy.2.2)

theorem EQ.trans (hwf: WF eg) {x y z: AppliedId} (h1: EQ eg x y) (h2: EQ eg y z) : EQ eg x z := by
  obtain ⟨hx, hy, hid1, hv1⟩ := (EQ.iff hwf).mp h1
  obtain ⟨-, hz, hid2, hv2⟩ := (EQ.iff hwf).mp h2
  have v := valid_find hwf x hx
  refine (EQ.iff hwf).mpr ⟨hx, hz, hid1.trans hid2, ?_⟩
  rw [← hid1] at hv2
  exact hv1.trans (hwf.group_perm _ v.1) (hwf.group_closed _ v.1) hv2

/-! ## `EQ` is invariant under renaming -/

theorem valid_map_slots {f: Slot → Slot} {x: AppliedId} (hx: Valid eg x) (hf: (x.args.map f).Nodup) :
    Valid eg (x.map_slots f) := ⟨hx.1, hf, by simp [AppliedId.map_slots, hx.2.2]⟩

theorem GVariant.map {g: PermGroup} {n: ℕ} (hperm: ∀ p ∈ g.perms, IsPerm n p) {a b: List Slot}
    (hb: b.length = n) (f: Slot → Slot) (h: GVariant g a b) : GVariant g (a.map f) (b.map f) := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨p, hp, ?_⟩
  simp only [List.map_map]
  apply List.map_congr_left
  intro j hj
  have : j < b.length := hb ▸ (hperm p hp).lt hj
  simp [List.getElem?_eq_getElem this]

theorem EQ.map_slots' (hwf: WF eg) (f: Slot → Slot) {x y: AppliedId} (h: EQ eg x y)
    (hfx: (x.args.map f).Nodup) (hfy: (y.args.map f).Nodup) : EQ eg (x.map_slots f) (y.map_slots f) := by
  obtain ⟨hx, hy, hid, hv⟩ := (EQ.iff hwf).mp h
  have vx := valid_find hwf x hx
  have vy := valid_find hwf y hy
  refine (EQ.iff hwf).mpr ⟨valid_map_slots hx hfx, valid_map_slots hy hfy, ?_⟩
  rw [find_map_slots hwf f x hx, find_map_slots hwf f y hy]
  exact ⟨hid, hv.map (hwf.group_perm _ vx.1) (hid ▸ vy.2.2) f⟩

theorem EQ.map_slots (hwf: WF eg) (m: Renaming) {x y: AppliedId} (h: EQ eg x y) :
    EQ eg (x.map_slots m) (y.map_slots m) :=
  h.map_slots' hwf m (h.1.2.1.map m.injective) (h.2.1.2.1.map m.injective)

-- `x` is equal to its canonical form.
theorem EQ.find (hwf: WF eg) {x: AppliedId} (hx: Valid eg x) : EQ eg x (eg.uf.find x) := by
  have v := valid_find hwf x hx
  refine (EQ.iff hwf).mpr ⟨hx, v, ?_⟩
  rw [find_find hwf x hx]
  exact ⟨rfl, GVariant.refl (hwf.group_id _ v.1) v.2.2⟩

-- Canonical applied-ids are equal iff they are variants of each other.
theorem EQ.canon_iff (hwf: WF eg) {x y: AppliedId} (hx: Valid eg x) (hy: Valid eg y)
    (cx: eg.uf.find x = x) (cy: eg.uf.find y = y) :
    EQ eg x y ↔ x.id = y.id ∧ GVariant (eg.cls x.id).group x.args y.args := by
  rw [EQ.iff hwf, cx, cy]
  exact ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩

end Slotted
