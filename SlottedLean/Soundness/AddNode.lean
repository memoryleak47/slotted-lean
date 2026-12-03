module

public import SlottedLean.Soundness.Alloc

@[expose] public section

/-! Soundness of `add_node`. -/

namespace Slotted

variable {input: Input} {eg: SlottedEGraph}

/-! ## Unfolding `add_node` -/

-- The free dense slots of a new e-class, as computed in `add_node`.
def new_free (shape: Node) (slots: List Slot) : List Slot :=
  (List.range slots.length).filter (· ∉ shape.bound_slots)

def new_group_step (slots free: List Slot) (group: PermGroup) (slots': List Slot) : PermGroup :=
  match perm_between free.length (rename_dense slots ⟨0, free⟩) (rename_dense slots' ⟨0, free⟩) with
  | some p => add_generator group p
  | none => group

-- The group of a new e-class, as computed in `add_node`.
def new_group (slots: List Slot) (all_slots: List (List Slot)) (free: List Slot) : PermGroup :=
  all_slots.foldl (new_group_step slots free) (PermGroup_trivial free.length)

theorem add_node_eq (eg: SlottedEGraph) (n: Node) : add_node eg n =
    match eg.hashcons[(strong_shape_all eg.uf (canon_node eg n)).1]? with
    | some x => (eg, rename_dense ((strong_shape_all eg.uf (canon_node eg n)).2.headD []) x)
    | none =>
      let shape := (strong_shape_all eg.uf (canon_node eg n)).1
      let slots := (strong_shape_all eg.uf (canon_node eg n)).2.headD []
      let free := new_free shape slots
      (alloc eg shape free (new_group slots (strong_shape_all eg.uf (canon_node eg n)).2 free),
        rename_dense slots ⟨eg.uf.classes.length, free⟩) := by
  unfold add_node
  generalize strong_shape_all eg.uf (canon_node eg n) = ss
  obtain ⟨shape, all⟩ := ss
  simp only
  cases eg.hashcons[shape]? <;> rfl

/-! ## Facts about strong shapes -/

theorem valid_of_map_slots {f: Slot → Slot} {n: Node} (h: NodeValid eg (n.map_slots f)) : NodeValid eg n := by
  intro c hc
  have hc' : c.map_slots f ∈ (n.map_slots f).children := by
    cases n <;> simp_all [Node.map_slots, Node.children]
    exact ⟨c, hc, rfl⟩
  obtain ⟨h1, h2, h3⟩ := h _ hc'
  exact ⟨h1, List.Nodup.of_map _ h2, by simpa [AppliedId.map_slots] using h3⟩

-- Everything we know about a slot list `sl` achieving the strong shape of `nc`.
theorem strong_shape_facts (hwf: WF eg) {nc: Node} (hnc: NodeValid eg nc) {sl: List Slot}
    (hsl: sl ∈ (strong_shape_all eg.uf nc).2) :
    sl.Nodup ∧ (∀ s ∈ (strong_shape_all eg.uf nc).1.slots, s < sl.length) ∧
    (∀ i < sl.length, i ∈ (strong_shape_all eg.uf nc).1.slots) ∧ NodeValid eg (strong_shape_all eg.uf nc).1 := by
  obtain ⟨v, hv, hw⟩ := mem_strong_shape_all hsl
  have spec := weak_shape_spec v
  have surj := weak_shape_surj v
  rw [hw] at spec surj
  refine ⟨spec.1, spec.2.1, surj, ?_⟩
  have hvv : NodeValid eg v := valid_variant hwf hnc hv
  rw [← spec.2.2] at hvv
  exact valid_of_map_slots hvv

theorem strong_shape_length_eq {uf: UnionFind} {nc: Node} {sl sl': List Slot}
    (h: sl ∈ (strong_shape_all uf nc).2) (h': sl' ∈ (strong_shape_all uf nc).2) : sl.length = sl'.length := by
  obtain ⟨v, -, hw⟩ := mem_strong_shape_all h
  obtain ⟨v', -, hw'⟩ := mem_strong_shape_all h'
  have := weak_shape_length_eq (v := v) (v' := v') (by rw [hw, hw'])
  rwa [hw, hw'] at this

-- The term of `nc` is the strong shape renamed by `sl`.
def sound_strong_shape (I: SoundInv input eg) (hwf: WF eg) {nc: Node} (hnc: NodeValid eg nc) (sl: List Slot)
    (hsl: sl ∈ (strong_shape_all eg.uf nc).2) :
    Proof input (node_term I.rep nc)
      (rename (Renaming.extend (List.range sl.length) sl) (node_term I.rep (strong_shape_all eg.uf nc).1)) :=
  let ⟨v, hv, hw⟩ := strong_shape_witness eg.uf nc sl hsl
  have spec := weak_shape_spec v
  have facts := strong_shape_facts hwf hnc hsl
  let m := Renaming.extend (List.range sl.length) sl
  have hmap : (strong_shape_all eg.uf nc).1.map_slots m = v := by
    rw [hw] at spec
    rw [← spec.2.2]
    apply Node.map_slots_congr
    intro s hs
    have hs' := facts.2.1 s hs
    rw [extend_range_apply facts.1 hs', List.getD_eq_getElem _ _ hs']
  let p1 := sound_variant I nc v hnc hv
  let p2 := node_term_rename I m (strong_shape_all eg.uf nc).1 facts.2.2.2
  Proof.Trans _ _ _ p1 (Proof.Sym _ _ (hmap ▸ p2))

/-! ## Groups of new e-classes -/

theorem perm_between_isPerm {a: ℕ} {x y: AppliedId} {p: Perm} (h: perm_between a x y = some p)
    (hx: x.args.Nodup) : IsPerm a p := by
  unfold perm_between at h
  split at h
  · rename_i hc
    obtain ⟨hlx, hly, hall⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    have hmem : ∀ s ∈ x.args, s ∈ y.args := fun s hs => by simpa using List.all_eq_true.mp hall s hs
    have hnodup : (x.args.map (y.args.idxOf ·)).Nodup := by
      apply hx.map_on
      intro a ha b hb hab
      exact (List.idxOf_inj (hmem a ha)).mp hab
    apply List.Subperm.perm_of_length_le
    · apply hnodup.subperm
      intro j hj
      simp only [List.mem_map] at hj
      obtain ⟨s, hs, rfl⟩ := hj
      simpa [← hly] using List.idxOf_lt_length_iff.mpr (hmem s hs)
    · simp [hlx]
  · simp at h

theorem allPerm_insert {n: ℕ} {s: Std.HashSet Perm} {p: Perm} (hs: AllPerm n s) (hp: IsPerm n p) :
    AllPerm n (s.insert p) := by
  intro q hq
  rw [Std.HashSet.mem_insert, beq_iff_eq] at hq
  rcases hq with rfl | hq
  · exact hp
  · exact hs q hq

def syms_insert {rep: Term} {n: ℕ} {s: Std.HashSet Perm} {p: Perm} (Sp: Sym input rep n p) (S: Syms input rep n s) :
    Syms input rep n (s.insert p) := fun q hq =>
  if h : p = q then h ▸ Sp else
    S q (by rw [Std.HashSet.mem_insert, beq_iff_eq] at hq; exact hq.resolve_left h)

theorem allPerm_add_generator {n: ℕ} {g: PermGroup} {p: Perm} (hg: AllPerm n g.perms) (hp: IsPerm n p) :
    AllPerm n (add_generator g p).perms :=
  allPerm_compose_closure _ (allPerm_insert hg hp)

theorem mem_add_generator {n: ℕ} {g: PermGroup} {p q: Perm} (hg: AllPerm n g.perms) (hp: IsPerm n p)
    (hq: q ∈ g.perms) : q ∈ (add_generator g p).perms :=
  subset_compose_closure _ (allPerm_insert hg hp) (by rw [Std.HashSet.mem_insert]; exact Or.inr hq)

def syms_add_generator {rep: Term} {n: ℕ} {g: PermGroup} {p: Perm} (hg: AllPerm n g.perms) (hp: IsPerm n p)
    (Sp: Sym input rep n p) (Sg: Syms input rep n g.perms) : Syms input rep n (add_generator g p).perms :=
  syms_compose_closure _ (allPerm_insert hg hp) (syms_insert Sp Sg)

theorem mem_trivial {n: ℕ} {q: Perm} : q ∈ (PermGroup_trivial n).perms ↔ q = List.range n := by
  simp only [PermGroup_trivial, Perm_identity, Std.HashSet.mem_insert, beq_iff_eq]
  constructor
  · rintro (h | h)
    · exact h.symm
    · simp at h
  · rintro rfl; exact Or.inl rfl

def syms_trivial (rep: Term) (n: ℕ) : Syms input rep n (PermGroup_trivial n).perms := fun _ hq =>
  (mem_trivial.mp hq) ▸ sym_id rep n

theorem allPerm_trivial (n: ℕ) : AllPerm n (PermGroup_trivial n).perms := by
  intro q hq; rw [mem_trivial.mp hq]; exact List.Perm.refl _

theorem compose_range {n: ℕ} : compose (List.range n) (List.range n) = List.range n := by
  simp only [compose]
  exact range_map_getD (by simp)

theorem closed_trivial (n: ℕ) : ∀ a ∈ (PermGroup_trivial n).perms, ∀ b ∈ (PermGroup_trivial n).perms,
    compose a b ∈ (PermGroup_trivial n).perms := by
  intro a ha b hb
  rw [mem_trivial.mp ha, mem_trivial.mp hb, compose_range]
  exact mem_trivial.mpr rfl

-- Proof-carrying facts about the group being built.
structure GroupOK (input: Input) (rep: Term) (n: ℕ) (g: PermGroup) : Type where
  syms : Syms input rep n g.perms
  perm : AllPerm n g.perms
  id : List.range n ∈ g.perms
  closed : ∀ a ∈ g.perms, ∀ b ∈ g.perms, compose a b ∈ g.perms

def groupOK_step {rep: Term} {slots free sl: List Slot} {g: PermGroup} (G: GroupOK input rep free.length g)
    (Sp: ∀ p, perm_between free.length (rename_dense slots ⟨0, free⟩) (rename_dense sl ⟨0, free⟩) = some p →
      IsPerm free.length p ×' Sym input rep free.length p) :
    GroupOK input rep free.length (new_group_step slots free g sl) :=
  match hp : perm_between free.length (rename_dense slots ⟨0, free⟩) (rename_dense sl ⟨0, free⟩) with
  | some p =>
    have heq : new_group_step slots free g sl = add_generator g p := by simp [new_group_step, hp]
    let ⟨hperm, sp⟩ := Sp p hp
    by
      rw [heq]
      exact { syms := syms_add_generator G.perm hperm sp G.syms
              perm := allPerm_add_generator G.perm hperm
              id := mem_add_generator G.perm hperm G.id
              closed := closed_compose_closure _ (allPerm_insert G.perm hperm) }
  | none =>
    have heq : new_group_step slots free g sl = g := by simp [new_group_step, hp]
    by rw [heq]; exact G

def groupOK_fold {rep: Term} {slots free: List Slot} {L0: List (List Slot)}
    (Sp: ∀ sl ∈ L0, ∀ p, perm_between free.length (rename_dense slots ⟨0, free⟩) (rename_dense sl ⟨0, free⟩) = some p →
      IsPerm free.length p ×' Sym input rep free.length p) :
    (L: List (List Slot)) → (∀ sl ∈ L, sl ∈ L0) → {g: PermGroup} → GroupOK input rep free.length g →
    GroupOK input rep free.length (L.foldl (new_group_step slots free) g)
  | [], _, _, G => G
  | sl :: L, hL, _, G =>
    groupOK_fold Sp L (fun s hs => hL s (List.mem_cons_of_mem _ hs))
      (groupOK_step G (Sp sl (hL sl List.mem_cons_self)))

/-! ## The result of `add_node` -/

structure NodeResult (I: SoundInv input eg) (n: Node) (res: SlottedEGraph × AppliedId) : Type where
  I' : SoundInv input res.1
  ext : I.Extends I'
  wf : WF res.1
  valid : Valid res.1 res.2
  mono : ∀ x, Valid eg x → Valid res.1 x
  -- the classes don't change their arity.
  proof : Proof input (node_term I.rep n) (I'.inst res.2)

theorem valid_rename_dense {x: AppliedId} {slots: List Slot} (hx: Valid eg x) (hslots: slots.Nodup)
    (hlt: ∀ s ∈ x.args, s < slots.length) : Valid eg (rename_dense slots x) :=
  ⟨hx.1, nodup_map_getD hx.2.1 hlt hslots, by simp [rename_dense, hx.2.2]⟩

def sound_add_node_hit (I: SoundInv input eg) (hwf: WF eg) (n: Node) (hn: NodeValid eg n) {x: AppliedId}
    (hlook: eg.hashcons[(strong_shape_all eg.uf (canon_node eg n)).1]? = some x) :
    NodeResult I n (eg, rename_dense ((strong_shape_all eg.uf (canon_node eg n)).2.headD []) x) :=
  let nc := canon_node eg n
  have hnc : NodeValid eg nc := valid_canon hwf hn
  let slots := (strong_shape_all eg.uf nc).2.headD []
  have hslots : slots ∈ (strong_shape_all eg.uf nc).2 :=
    headD_mem (strong_shape_all_ne_nil (mem_node_variants_self hwf hnc))
  have facts := strong_shape_facts hwf hnc hslots
  have hx := (hwf.hashcons_valid _ x hlook).1
  have hlt : ∀ s ∈ x.args, s < slots.length := fun s hs => facts.2.1 s (hwf.hashcons_slots _ x hlook s hs)
  let m := Renaming.extend (List.range slots.length) slots
  have hmap : x.args.map m = x.args.map (slots.getD · 0) := List.map_congr_left (fun s hs => by
    rw [extend_range_apply facts.1 (hlt s hs), List.getD_eq_getElem _ _ (hlt s hs)])
  -- `n ~ nc ~ rename m shape ~ rename m x ~ x.map m`
  let p0 := sound_canon I hwf n hn
  let p1 := sound_strong_shape I hwf hnc slots hslots
  let p2 := Proof.Rename _ _ m (I.hashcons _ x hlook)
  let p3 := inst_rename hx.2.1 (I.irr hx) m
  { I' := I
    ext := fun _ _ => rfl
    wf := hwf
    valid := valid_rename_dense hx facts.1 hlt
    mono := fun _ h => h
    proof := by
      show Proof input _ (inst (I.rep x.id) (x.args.map (slots.getD · 0)))
      rw [← hmap]
      exact Proof.Trans _ _ _ p0 (Proof.Trans _ _ _ p1 (Proof.Trans _ _ _ p2 p3)) }

def sound_add_node_miss (I: SoundInv input eg) (hwf: WF eg) (n: Node) (hn: NodeValid eg n) :
    let shape := (strong_shape_all eg.uf (canon_node eg n)).1
    let slots := (strong_shape_all eg.uf (canon_node eg n)).2.headD []
    let free := new_free shape slots
    NodeResult I n (alloc eg shape free (new_group slots (strong_shape_all eg.uf (canon_node eg n)).2 free),
      rename_dense slots ⟨eg.uf.classes.length, free⟩) :=
  let nc := canon_node eg n
  have hnc : NodeValid eg nc := valid_canon hwf hn
  let shape := (strong_shape_all eg.uf nc).1
  let all := (strong_shape_all eg.uf nc).2
  let slots := all.headD []
  have hslots : slots ∈ all := headD_mem (strong_shape_all_ne_nil (mem_node_variants_self hwf hnc))
  have facts := strong_shape_facts hwf hnc hslots
  let free := new_free shape slots
  have hfree : free.Nodup := List.nodup_range.filter _
  have hfree_lt : ∀ j ∈ free, j < slots.length := fun j hj => by
    simp only [free, new_free, List.mem_filter, List.mem_range] at hj; exact hj.1
  have hirr : Irr input (node_term I.rep shape) free :=
    (irr_node_term I shape facts.2.2.2).mono (fun s hs => by
      simp only [List.mem_filter, decide_eq_true_eq] at hs
      simp only [free, new_free, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨facts.2.1 s hs.1, hs.2⟩)
  let R := alloc_rep I shape free
  have hR := alloc_rep_irr I hfree hirr
  -- `nc ~ inst R (free renamed by sl)`, for every slot list `sl` achieving the strong shape.
  let via (sl: List Slot) (hsl: sl ∈ all) : Proof input (node_term I.rep nc) (inst R (free.map (sl.getD · 0))) :=
    have hlen : slots.length = sl.length := strong_shape_length_eq hslots hsl
    have facts' := strong_shape_facts hwf hnc hsl
    let m := Renaming.extend (List.range sl.length) sl
    have hmap : free.map m = free.map (sl.getD · 0) := List.map_congr_left (fun j hj => by
      have hj' : j < sl.length := hlen ▸ hfree_lt j hj
      rw [extend_range_apply facts'.1 hj', List.getD_eq_getElem _ _ hj'])
    let a := sound_strong_shape I hwf hnc sl hsl
    let b := Proof.Rename _ _ m (alloc_rep_inst I hfree hirr)
    let c := inst_rename hfree hR m
    hmap ▸ Proof.Trans _ _ _ a (Proof.Trans _ _ _ b c)
  -- every generator is a symmetry.
  have Sp : ∀ sl ∈ all, ∀ p,
      perm_between free.length (rename_dense slots ⟨0, free⟩) (rename_dense sl ⟨0, free⟩) = some p →
      IsPerm free.length p ×' Sym input R free.length p := fun sl hsl p hp =>
    have hlen : slots.length = sl.length := strong_shape_length_eq hslots hsl
    have facts' := strong_shape_facts hwf hnc hsl
    have hy : (free.map (sl.getD · 0)).Nodup := nodup_map_getD hfree (fun j hj => hlen ▸ hfree_lt j hj) facts'.1
    have hperm : IsPerm free.length p :=
      perm_between_isPerm hp (nodup_map_getD hfree hfree_lt facts.1)
    have hpm : p.map ((free.map (sl.getD · 0)).getD · 0) = free.map (slots.getD · 0) := perm_between_map hp
    let q : Proof input (inst R (free.map (sl.getD · 0))) (inst R (p.map ((free.map (sl.getD · 0)).getD · 0))) :=
      hpm ▸ Proof.Trans _ _ _ (Proof.Sym _ _ (via sl hsl)) (via slots hslots)
    ⟨hperm, sym_of_instance hperm hR hy (by simp) q⟩
  let G := new_group slots all free
  let GOK : GroupOK input R free.length G :=
    groupOK_fold Sp all (fun _ h => h)
      { syms := syms_trivial R free.length, perm := allPerm_trivial free.length,
        id := mem_trivial.mpr rfl, closed := closed_trivial free.length }
  have hfs : ∀ s ∈ free, s ∈ shape.slots := fun j hj => facts.2.2.1 j (hfree_lt j hj)
  let I' := sound_alloc I hwf facts.2.2.2 hfree hirr GOK.syms
  have hrep : I'.rep eg.num_classes = R := ite_eq_left rfl
  { I' := I'
    ext := fun i hi => ite_eq_right (Nat.ne_of_lt hi)
    wf := wf_alloc hwf facts.2.2.2 hfree hfs GOK.perm GOK.id GOK.closed
    valid := ⟨by rw [alloc_num_classes]; exact Nat.lt_succ_self _, nodup_map_getD hfree hfree_lt facts.1,
      by simp only [rename_dense, List.length_map]; exact alloc_arity_self.symm⟩
    mono := fun _ h => valid_alloc h
    proof := by
      show Proof input _ (inst (I'.rep eg.num_classes) (free.map (slots.getD · 0)))
      rw [hrep]
      exact Proof.Trans _ _ _ (sound_canon I hwf n hn) (via slots hslots) }

def sound_add_node (I: SoundInv input eg) (hwf: WF eg) (n: Node) (hn: NodeValid eg n) :
    NodeResult I n (add_node eg n) :=
  match hlook : eg.hashcons[(strong_shape_all eg.uf (canon_node eg n)).1]? with
  | some _ => by rw [add_node_eq, hlook]; exact sound_add_node_hit I hwf n hn hlook
  | none => by rw [add_node_eq, hlook]; exact sound_add_node_miss I hwf n hn

end Slotted
