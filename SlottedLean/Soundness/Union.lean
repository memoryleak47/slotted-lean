module

public import SlottedLean.Soundness.SetClass

@[expose] public section

/-! Soundness of `UnionFind.union`. -/

namespace Slotted

variable {input: Input}

/-! ## Unfolding `union` -/

def union_sym (uf: UnionFind) (x y: AppliedId) (shrunk: Bool) : UnionFind × Bool :=
  let c := uf.classes[x.id]!
  match perm_between c.arity x y with
  | none => (uf, shrunk)
  | some p =>
    if c.group.perms.contains p then (uf, shrunk) else
    (⟨uf.classes.set x.id { c with group := add_generator c.group p }⟩, true)

def move_step (uf: UnionFind) (n: ℕ) (b: AppliedId) (group: PermGroup) (a': AppliedId) : PermGroup :=
  match perm_between n b (uf.find a') with
  | some p => if group.perms.contains p then group else add_generator group p
  | none => group

def union_move (uf: UnionFind) (a b: AppliedId) : UnionFind × Bool :=
  let c := uf.classes[a.id]!
  let leader : AppliedId := ⟨b.id, b.args.map (a.args.idxOf ·)⟩
  let uf : UnionFind := ⟨uf.classes.set a.id { c with leader }⟩
  let cb := uf.classes[b.id]!
  let group := (uf.applied_id_variants a).foldl (move_step uf cb.arity b) cb.group
  (⟨uf.classes.set b.id { cb with group }⟩, true)

theorem union_eq (uf: UnionFind) (x y: AppliedId) : uf.union x y =
    let r := uf.shrink_union x y
    if r.2.1.id = r.2.2.1.id then union_sym r.1 r.2.1 r.2.2.1 r.2.2.2
    else if r.2.1.id < r.2.2.1.id then union_move r.1 r.2.2.1 r.2.1
    else union_move r.1 r.2.1 r.2.2.1 := by
  unfold UnionFind.union
  dsimp only
  split_ifs <;> rfl

/-! ## Helpers -/

-- `x ~ y` with the same id and rearranged slots yields the symmetry `perm_between x y`.
def sym_of_eq {eg: SlottedEGraph} (I: SoundInv input eg) {x y: AppliedId} (hx: Valid eg x) (hy: Valid eg y)
    (hid: x.id = y.id) {p: Perm} (hp: perm_between (eg.arity x.id) x y = some p)
    (q: Proof input (I.inst x) (I.inst y)) :
    IsPerm (eg.arity x.id) p ×' Sym input (I.rep x.id) (eg.arity x.id) p :=
  have hperm := perm_between_isPerm hp hx.2.1
  have hpm : p.map (y.args.getD · 0) = x.args := perm_between_map hp
  let q' : Proof input (inst (I.rep x.id) y.args) (inst (I.rep x.id) (p.map (y.args.getD · 0))) := by
    rw [hpm]
    have := Proof.Sym _ _ q
    simp only [SoundInv.inst] at this
    rw [hid] at this ⊢
    exact this
  ⟨hperm, sym_of_instance hperm (hx.2.2 ▸ I.irr hx) hy.2.1 (by rw [hid]; exact hy.2.2) q'⟩

-- Turning `inst A a ~ inst B b` (with `b ⊆ a`) into a union-find entry `A ↦ B[positions of b in a]`.
def transfer {repA repB: Term} {a b: List Slot} (IA: Irr input repA (List.range a.length))
    (IB: Irr input repB (List.range b.length)) (ha: a.Nodup) (hb: b.Nodup) (hsub: ∀ s ∈ b, s ∈ a)
    (q: Proof input (inst repA a) (inst repB b)) (args: List Slot) (hargs: args.Nodup)
    (hlen: args.length = a.length) :
    Proof input (inst repA args) (inst repB ((b.map (a.idxOf ·)).map (args.getD · 0))) :=
  let m := Renaming.extend a args
  have hm : ∀ j < a.length, m (a.getD j 0) = args.getD j 0 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hlen ▸ hj)]
    exact extend_apply a args ha hargs hlen.symm j hj
  have hma : a.map m = args := by
    apply List.ext_getElem (by simp [hlen])
    intro j h1 h2
    have := hm j (by simpa using h1)
    simp only [List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getD_eq_getElem _ _ h2] at this
    exact this
  have hmb : b.map m = (b.map (a.idxOf ·)).map (args.getD · 0) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro s hs
    have hlt := List.idxOf_lt_length_iff.mpr (hsub s hs)
    have := hm _ hlt
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf] at this
    exact this
  let I1 := inst_rename ha IA m
  let I2 := inst_rename hb IB m
  let r := Proof.Rename _ _ m q
  let t := Proof.Trans _ _ _ (Proof.Sym _ _ I1) (Proof.Trans _ _ _ r I2)
  by rw [hma, hmb] at t; exact t

theorem length_eq_of_sub {a b: List Slot} (ha: a.Nodup) (hb: b.Nodup) (h1: ∀ s ∈ a, s ∈ b)
    (h2: ∀ s ∈ b, s ∈ a) : a.length = b.length :=
  Nat.le_antisymm (ha.subperm h1).length_le (hb.subperm h2).length_le

/-! ## Results -/

structure UnionResult {eg: SlottedEGraph} (I: SoundInv input eg) (res: UnionFind × Bool) : Type
    extends UFStep I res.1 where
  meas : (res.2 = false ∧ res.1 = eg.uf) ∨ (res.2 = true ∧ MLt (μ { eg with uf := res.1 }) (μ eg))

/-! ## The symmetry case -/

def sound_union_sym {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x y: AppliedId}
    (hx: Valid eg x) (hy: Valid eg y) (hid: x.id = y.id) (lx: eg.is_leader x.id)
    (q: Proof input (I.inst x) (I.inst y)) (shrunk: Bool) :
    UFStep I (union_sym eg.uf x y shrunk).1 ×'
      ((union_sym eg.uf x y shrunk = (eg.uf, shrunk)) ∨
        ((union_sym eg.uf x y shrunk).2 = true ∧ MLt (μ { eg with uf := (union_sym eg.uf x y shrunk).1 }) (μ eg))) :=
  match hp : perm_between (eg.arity x.id) x y with
  | none => by
    have : union_sym eg.uf x y shrunk = (eg.uf, shrunk) := by
      simp only [union_sym]; rw [show (eg.uf.classes[x.id]!).arity = eg.arity x.id from rfl, hp]
    rw [this]
    exact ⟨UFStep.refl I hwf, Or.inl rfl⟩
  | some p =>
    let c := eg.cls x.id
    if hc : c.group.perms.contains p then by
      have : union_sym eg.uf x y shrunk = (eg.uf, shrunk) := by
        simp only [union_sym]; rw [show (eg.uf.classes[x.id]!).arity = eg.arity x.id from rfl, hp]
        exact ite_eq_left hc
      rw [this]
      exact ⟨UFStep.refl I hwf, Or.inl rfl⟩
    else
      let S := sym_of_eq I hx hy hid hp q
      let G := (GroupOK.of_inv I hwf hx.1).add S.1 S.2
      have heq : union_sym eg.uf x y shrunk = ((set_cls eg x.id { c with group := add_generator c.group p }).uf, true) := by
        simp only [union_sym]; rw [show (eg.uf.classes[x.id]!).arity = eg.arity x.id from rfl, hp]
        exact ite_eq_right hc
      have hnp : p ∉ c.group.perms := fun h => hc (Std.HashSet.mem_iff_contains.mp h)
      by
        rw [heq]
        exact ⟨{ I' := sound_set_group I hx.1 G
                 ext := fun _ _ => rfl
                 wf := wf_set_group hwf hx.1 G.perm G.id G.closed
                 mono := fun _ h => valid_set_cls (c := { c with group := add_generator c.group p }) hx.1 rfl h },
          Or.inr ⟨rfl, μ_set_group_lt hx.1 lx (fun _ h => mem_add_generator (hwf.group_perm x.id hx.1) S.1 h)
            (subset_compose_closure _ (allPerm_insert (hwf.group_perm x.id hx.1) S.1)
              (by simp [Std.HashSet.mem_insert])) hnp G.perm⟩⟩

/-! ## The union-find move -/

def groupOK_move_step {rep: Term} {n m: ℕ} {uf: UnionFind} {b a': AppliedId} {g: PermGroup}
    (Sp: ∀ p, perm_between m b (uf.find a') = some p → IsPerm n p ×' Sym input rep n p)
    (G: GroupOK input rep n g) : GroupOK input rep n (move_step uf m b g a') :=
  match hp : perm_between m b (uf.find a') with
  | some p =>
    if hc : g.perms.contains p then
      have heq : move_step uf m b g a' = g := by simp [move_step, hp, hc]
      by rw [heq]; exact G
    else
      have heq : move_step uf m b g a' = add_generator g p := by simp [move_step, hp, hc]
      by rw [heq]; exact G.add (Sp p hp).1 (Sp p hp).2
  | none =>
    have heq : move_step uf m b g a' = g := by simp [move_step, hp]
    by rw [heq]; exact G

def groupOK_move_fold {rep: Term} {n m: ℕ} {uf: UnionFind} {b: AppliedId} {L0: List AppliedId}
    (Sp: ∀ a' ∈ L0, ∀ p, perm_between m b (uf.find a') = some p → IsPerm n p ×' Sym input rep n p) :
    (L: List AppliedId) → (∀ a' ∈ L, a' ∈ L0) → {g: PermGroup} → GroupOK input rep n g →
    GroupOK input rep n (L.foldl (move_step uf m b) g)
  | [], _, _, G => G
  | a' :: L, hL, _, G =>
    groupOK_move_fold Sp L (fun s hs => hL s (List.mem_cons_of_mem _ hs))
      (groupOK_move_step (Sp a' (hL a' List.mem_cons_self)) G)

-- After making `i` point to the leader `l`, applied-ids of `i` canonicalize in one step.
theorem find_moved {eg: SlottedEGraph} {i: Id} {l z: AppliedId} (hz: z.id = i) (hne: l.id ≠ i)
    (hlead: eg.is_leader l.id) (hcls: (eg.cls i).leader = l) : eg.uf.find z = apply_uf_entry z l := by
  have hcz : (eg.cls z.id).leader = l := by rw [hz]; exact hcls
  rw [find_step (by rw [hcz, hz]; exact Ne.symm hne), hcz]
  exact find_self hlead.symm

def sound_union_move {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {a b: AppliedId}
    (ha: Valid eg a) (hb: Valid eg b) (hlt: b.id < a.id) (la: eg.is_leader a.id) (lb: eg.is_leader b.id)
    (s1: ∀ s ∈ a.args, s ∈ b.args) (s2: ∀ s ∈ b.args, s ∈ a.args)
    (q: Proof input (I.inst a) (I.inst b)) :
    UFStep I (union_move eg.uf a b).1 ×'
      ((union_move eg.uf a b).2 = true ∧ MLt (μ { eg with uf := (union_move eg.uf a b).1 }) (μ eg)) :=
  let l : AppliedId := ⟨b.id, b.args.map (a.args.idxOf ·)⟩
  let ca : Class := { eg.cls a.id with leader := l }
  let eg2 := set_cls eg a.id ca
  have hne : b.id ≠ a.id := Nat.ne_of_lt hlt
  have hlen : a.args.length = b.args.length := length_eq_of_sub ha.2.1 hb.2.1 s1 s2
  have harity : eg.arity b.id = eg.arity a.id := by rw [← hb.2.2, ← ha.2.2, hlen]
  have hl2 : l.args.Nodup := hb.2.1.map_on (fun x hx y _ h => (List.idxOf_inj (s2 x hx)).mp h)
  have hl3 : l.args.length = eg.arity l.id := by simp [l, hb.2.2]
  have hl4 : ∀ j ∈ l.args, j < eg.arity a.id := by
    intro j hj
    simp only [l, List.mem_map] at hj
    obtain ⟨s, hs, rfl⟩ := hj
    rw [← ha.2.2]; exact List.idxOf_lt_length_iff.mpr (s2 s hs)
  let P : ∀ args: List Slot, args.Nodup → args.length = eg.arity a.id →
      Proof input (inst (I.rep a.id) args) (inst (I.rep l.id) (apply_uf_entry ⟨a.id, args⟩ l).args) :=
    fun args hargs hlen' => transfer (I.irr ha) (I.irr hb) ha.2.1 hb.2.1 s2 q args hargs (by rw [hlen', ha.2.2])
  let I2 : SoundInv input eg2 := sound_set_leader I ha.1 (l := l) P
  have hwf2 : WF eg2 := wf_set_leader hwf ha.1 hb.1 hl2 hl3 hl4 hne (Or.inr ⟨harity, hlt⟩)
  have hC2 := set_cls_cls (eg := eg) (c := ca) ha.1
  have hv2 : ∀ x, Valid eg x → Valid eg2 x := fun x h => valid_set_cls (c := ca) ha.1 rfl h
  have hb2 := hv2 b hb
  have ha2 := hv2 a ha
  have lb2 : eg2.is_leader b.id := by
    rw [set_cls_is_leader ha.1, ite_eq_right (Ne.symm hne)]; exact lb
  have hla : (eg2.cls a.id).leader = l := by rw [hC2, ite_eq_left rfl]
  let cb := eg2.cls b.id
  -- every variant of `a` yields a symmetry of `b`.
  have Sp : ∀ a' ∈ eg2.uf.applied_id_variants a, ∀ p, perm_between cb.arity b (eg2.uf.find a') = some p →
      IsPerm (eg2.arity b.id) p ×' Sym input (I2.rep b.id) (eg2.arity b.id) p := fun a' ha' p hp =>
    have hva' : Valid eg2 a' := valid_applied_variant hwf2 ha2 ha'
    have hid' : a'.id = a.id := by obtain ⟨σ, -, rfl⟩ := mem_applied_id_variants.mp ha'; rfl
    have hfind : eg2.uf.find a' = apply_uf_entry a' l := find_moved hid' hne lb2 hla
    let r1 : Proof input (I2.inst b) (I2.inst a) := Proof.Sym _ _ q
    let r2 := sound_applied_variant I2 ha2 ha'
    let r3 := sound_find I2 hwf2 a' hva'
    sym_of_eq I2 hb2 (valid_find hwf2 a' hva') (by rw [hfind]; rfl) hp
      (Proof.Trans _ _ _ r1 (Proof.Trans _ _ _ r2 r3))
  let L := eg2.uf.applied_id_variants a
  let G := groupOK_move_fold Sp L (fun _ h => h) (GroupOK.of_inv I2 hwf2 hb2.1)
  let g := L.foldl (move_step eg2.uf cb.arity b) cb.group
  have heq : union_move eg.uf a b = ((set_cls eg2 b.id { cb with group := g }).uf, true) := rfl
  have m1 : μ1 eg2 + 1 = μ1 eg := μ1_set_unleader (c := ca) ha.1 la hne
  have m2 : μ1 (set_cls eg2 b.id { cb with group := g }) = μ1 eg2 := (μ_set_same (eg := eg2) (c := { cb with group := g }) hb2.1 rfl rfl).1
  by
    rw [heq]
    exact ⟨{ I' := sound_set_group I2 hb2.1 G
             ext := fun _ _ => rfl
             wf := wf_set_group hwf2 hb2.1 G.perm G.id G.closed
             mono := fun x h => valid_set_cls (c := { cb with group := g }) hb2.1 rfl (hv2 x h) },
      rfl, by
        unfold MLt μ
        left
        show μ1 (set_cls eg2 b.id { cb with group := g }) < μ1 eg
        rw [m2]
        omega⟩

/-! ## `union` -/

def sound_union {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x y: AppliedId}
    (hx: Valid eg x) (hy: Valid eg y) (p: Proof input (I.inst x) (I.inst y)) :
    UnionResult I (eg.uf.union x y) :=
  let R := sound_shrink_union I hwf hx hy p false
  let r := eg.uf.shrink_union x y false
  let eg1 : SlottedEGraph := { eg with uf := r.1 }
  let q : Proof input (R.I'.inst r.2.1) (R.I'.inst r.2.2.1) :=
    Proof.Trans _ _ _ (Proof.Sym _ _ R.px) (Proof.Trans _ _ _ p R.py)
  have comb : ∀ {uf2: UnionFind}, MLt (μ { eg1 with uf := uf2 }) (μ eg1) → MLt (μ { eg with uf := uf2 }) (μ eg) := by
    intro uf2 h
    rcases R.meas with ⟨h1, _⟩ | ⟨h1, _⟩
    · have e : μ eg1 = μ eg := by show μ { eg with uf := r.1 } = μ eg; rw [h1]
      rw [← e]; exact h
    · exact h.trans h1
  by
    rw [union_eq]
    dsimp only
    split
    · rename_i hid
      let S := sound_union_sym (eg := eg1) R.I' R.wf R.vx R.vy hid R.lx q r.2.2.2
      refine { toUFStep := R.toUFStep.trans hwf S.1, meas := ?_ }
      rcases S.2 with h | ⟨h1, h2⟩
      · rw [h]
        dsimp only
        rcases R.meas with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨b, a⟩
        · exact Or.inr ⟨b, a⟩
      · exact Or.inr ⟨h1, comb h2⟩
    · split
      · rename_i hid hlt
        let M := sound_union_move (eg := eg1) R.I' R.wf R.vy R.vx hlt R.ly R.lx R.sub2 R.sub1 (Proof.Sym _ _ q)
        exact { toUFStep := R.toUFStep.trans hwf M.1, meas := Or.inr ⟨M.2.1, comb M.2.2⟩ }
      · rename_i hid hlt
        have hlt' := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hid)
        let M := sound_union_move (eg := eg1) R.I' R.wf R.vx R.vy hlt' R.lx R.ly R.sub1 R.sub2 q
        exact { toUFStep := R.toUFStep.trans hwf M.1, meas := Or.inr ⟨M.2.1, comb M.2.2⟩ }

end Slotted
