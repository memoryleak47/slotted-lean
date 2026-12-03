module

public import SlottedLean.Soundness.Rename
public import SlottedLean.Soundness.Find

@[expose] public section

/-! Symmetries of e-classes, and soundness of the group closure `add_generator`. -/

namespace Slotted

variable {input: Input}

/-! ## Permutations -/

-- `p` is a permutation of the positions `0, ..., n-1`.
def IsPerm (n: ℕ) (p: Perm) : Prop := p.Perm (List.range n)

theorem IsPerm.length {n: ℕ} {p: Perm} (h: IsPerm n p) : p.length = n := by
  simpa using h.length_eq

theorem IsPerm.lt {n: ℕ} {p: Perm} (h: IsPerm n p) {j: ℕ} (hj: j ∈ p) : j < n := by
  simpa using h.subset hj

-- Picking the args at the positions of a permutation yields again args without duplicates.
theorem IsPerm.variant_nodup {n: ℕ} {p: Perm} (hp: IsPerm n p) {args: List Slot} (hargs: args.Nodup)
    (hlen: args.length = n) : (p.map (args.getD · 0)).Nodup :=
  nodup_map_getD (hp.nodup_iff.mpr List.nodup_range) (fun _ hj => hlen ▸ hp.lt hj) hargs

theorem IsPerm.variant_length {n: ℕ} {p: Perm} (hp: IsPerm n p) {args: List Slot} :
    (p.map (args.getD · 0)).length = n := by simp [hp.length]

theorem range_map_getD {args: List Slot} {n: ℕ} (hlen: args.length = n) :
    (List.range n).map (args.getD · 0) = args := by
  subst hlen
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

theorem isPerm_compose {n: ℕ} {a b: Perm} (ha: IsPerm n a) (hb: IsPerm n b) : IsPerm n (compose a b) := by
  unfold IsPerm compose
  have : (List.range n).map (a.getD · 0) = a := range_map_getD ha.length
  have h1 := hb.map (a.getD · 0)
  rw [this] at h1
  exact h1.trans ha

theorem compose_variant {n: ℕ} {a b: Perm} (ha: IsPerm n a) (hb: IsPerm n b) (args: List Slot) :
    (compose a b).map (args.getD · 0) = b.map ((a.map (args.getD · 0)).getD · 0) := by
  simp only [compose, List.map_map]
  apply List.map_congr_left
  intro j hj
  have hj' : j < a.length := ha.length ▸ hb.lt hj
  simp [List.getElem?_eq_getElem hj']

/-! ## Symmetries -/

-- `p` is a symmetry of the e-class with representative `rep` and arity `n`.
def Sym (input: Input) (rep: Term) (n: ℕ) (p: Perm) : Type :=
  ∀ args : List Slot, args.Nodup → args.length = n →
    Proof input (inst rep args) (inst rep (p.map (args.getD · 0)))

def sym_id (rep: Term) (n: ℕ) : Sym input rep n (List.range n) := fun args _ hlen => by
  rw [range_map_getD hlen]; exact Proof.Refl _

def sym_compose {rep: Term} {n: ℕ} {a b: Perm} (ha: IsPerm n a) (hb: IsPerm n b)
    (sa: Sym input rep n a) (sb: Sym input rep n b) : Sym input rep n (compose a b) := fun args hargs hlen =>
  let args1 := a.map (args.getD · 0)
  let p1 := sa args hargs hlen
  let p2 := sb args1 (ha.variant_nodup hargs hlen) ha.variant_length
  (compose_variant ha hb args).symm ▸ Proof.Trans _ _ _ p1 p2

-- A single instance of a symmetry already implies it for all args, as only the positions of `rep` matter.
def sym_of_instance {rep: Term} {n: ℕ} {p: Perm} (hp: IsPerm n p) (I: Irr input rep (List.range n))
    {y: List Slot} (hy: y.Nodup) (hlen: y.length = n)
    (q: Proof input (inst rep y) (inst rep (p.map (y.getD · 0)))) : Sym input rep n p := fun args hargs hlen' =>
  let m := Renaming.extend y args
  have hm : ∀ j < n, m (y.getD j 0) = args.getD j 0 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (hlen ▸ hj), List.getD_eq_getElem _ _ (hlen' ▸ hj)]
    exact extend_apply y args hy hargs (hlen.trans hlen'.symm) j (hlen ▸ hj)
  have hmy : y.map m = args := by
    apply List.ext_getElem (by simp [hlen, hlen'])
    intro j h1 h2
    have := hm j (by simpa [hlen] using h1)
    simp only [List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getD_eq_getElem _ _ h2] at this
    exact this
  have hmv : (p.map (y.getD · 0)).map m = p.map (args.getD · 0) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro j hj
    exact hm j (hp.lt hj)
  have hvar : (p.map (y.getD · 0)).Nodup := hp.variant_nodup hy hlen
  let I1 := inst_rename hy (hlen ▸ I) m
  let I2 := inst_rename hvar (hp.variant_length (args := y) ▸ I) m
  let r := Proof.Rename _ _ m q
  -- `inst args = inst (y.map m) ~ rename m (inst y) ~ rename m (inst (p·y)) ~ inst ((p·y).map m) = inst (p·args)`
  let t := Proof.Trans _ _ _ (Proof.Sym _ _ I1) (Proof.Trans _ _ _ r I2)
  by rw [hmy, hmv] at t; exact t

/-! ## Finding witnesses -/

-- Computably finds an element of `l` satisfying `P`, given that one exists.
def find_witness {α: Type} (l: List α) (P: α → Bool) (h: ∃ a ∈ l, P a = true) : {a // a ∈ l ∧ P a = true} :=
  match hf : l.find? P with
  | some a => ⟨a, List.mem_of_find?_eq_some hf, List.find?_some hf⟩
  | none => False.elim (by
    rw [List.find?_eq_none] at hf
    obtain ⟨a, ha, hpa⟩ := h
    simp [hf a ha] at hpa)

/-! ## Group closure -/

theorem nodup_toList (s: Std.HashSet Perm) : s.toList.Nodup := by
  have := Std.HashSet.distinct_toList (m := s)
  exact this.imp (fun h heq => by simp [heq] at h)

theorem mem_foldl_insert {α: Type} (f: α → Perm) (p: Perm) :
    (L: List α) → (acc: Std.HashSet Perm) →
    (p ∈ L.foldl (fun acc b => acc.insert (f b)) acc ↔ p ∈ acc ∨ ∃ b ∈ L, f b = p)
  | [], acc => by simp
  | b :: L, acc => by
    rw [List.foldl_cons, mem_foldl_insert f p L, Std.HashSet.mem_insert]
    simp only [beq_iff_eq, List.mem_cons, exists_eq_or_imp]
    tauto

theorem mem_compose_all {s: Std.HashSet Perm} {p: Perm} :
    p ∈ compose_all s ↔ p ∈ s ∨ ∃ a ∈ s.toList, ∃ b ∈ s.toList, compose a b = p := by
  unfold compose_all
  simp only [Std.HashSet.fold_eq_foldl_toList]
  generalize s.toList = L
  suffices h : ∀ (L': List Perm) (acc: Std.HashSet Perm),
      p ∈ L'.foldl (fun acc a => L.foldl (fun acc b => acc.insert (compose a b)) acc) acc ↔
      p ∈ acc ∨ ∃ a ∈ L', ∃ b ∈ L, compose a b = p from h L s
  intro L' 
  induction L' with
  | nil => simp
  | cons a L' ih =>
    intro acc
    rw [List.foldl_cons, ih, mem_foldl_insert]
    simp only [List.mem_cons, exists_eq_or_imp]
    rw [or_assoc]

-- All elements of `s` are symmetries.
def Syms (input: Input) (rep: Term) (n: ℕ) (s: Std.HashSet Perm) : Type :=
  ∀ p, p ∈ s → Sym input rep n p

def AllPerm (n: ℕ) (s: Std.HashSet Perm) : Prop := ∀ p ∈ s, IsPerm n p

theorem allPerm_compose_all {n: ℕ} {s: Std.HashSet Perm} (hs: AllPerm n s) : AllPerm n (compose_all s) := by
  intro p hp
  rcases mem_compose_all.mp hp with hp | ⟨a, ha, b, hb, rfl⟩
  · exact hs p hp
  · exact isPerm_compose (hs a (Std.HashSet.mem_toList.mp ha)) (hs b (Std.HashSet.mem_toList.mp hb))

def syms_compose_all {rep: Term} {n: ℕ} {s: Std.HashSet Perm} (hs: AllPerm n s) (S: Syms input rep n s) :
    Syms input rep n (compose_all s) := fun p hp =>
  if hin : s.contains p then S p (Std.HashSet.mem_iff_contains.mpr hin) else
  have hex : ∃ ab ∈ s.toList.flatMap (fun a => s.toList.map (a, ·)), (compose ab.1 ab.2 == p) = true := by
    rcases mem_compose_all.mp hp with hp | ⟨a, ha, b, hb, h⟩
    · exact absurd (Std.HashSet.mem_iff_contains.mp hp) hin
    · simp only [Std.HashSet.mem_toList] at ha hb
      exact ⟨(a, b), by simp [ha, hb], by simp [h]⟩
  let ⟨(a, b), hmem, heq⟩ := find_witness _ _ hex
  have hab : a ∈ s ∧ b ∈ s := by
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hmem
    obtain ⟨a', ha', b', hb', rfl, rfl⟩ := hmem
    exact ⟨Std.HashSet.mem_toList.mp ha', Std.HashSet.mem_toList.mp hb'⟩
  have heq : compose a b = p := by simpa using heq
  heq ▸ sym_compose (hs a hab.1) (hs b hab.2) (S a hab.1) (S b hab.2)

-- The number of permutations of `n` positions bounds the size of `s`.
theorem size_le_of_allPerm {n: ℕ} {s: Std.HashSet Perm} (hs: AllPerm n s) :
    s.size ≤ (List.range n).permutations.length := by
  rw [← Std.HashSet.length_toList]
  apply List.Subperm.length_le
  apply (nodup_toList s).subperm
  intro p hp
  exact List.mem_permutations.mpr (hs p (Std.HashSet.mem_toList.mp hp))

theorem compose_closure_eq (s: Std.HashSet Perm) :
    compose_closure s = if (compose_all s).size ≤ s.size then s else compose_closure (compose_all s) := by
  rw [compose_closure.eq_1]

theorem allPerm_compose_closure {n: ℕ} (s: Std.HashSet Perm) (hs: AllPerm n s) :
    AllPerm n (compose_closure s) := by
  rw [compose_closure_eq]
  split
  · exact hs
  · exact allPerm_compose_closure _ (allPerm_compose_all hs)
termination_by (List.range n).permutations.length - s.size
decreasing_by
  have := size_le_of_allPerm (allPerm_compose_all hs)
  omega

def syms_compose_closure {rep: Term} {n: ℕ} (s: Std.HashSet Perm) (hs: AllPerm n s) (S: Syms input rep n s) :
    Syms input rep n (compose_closure s) :=
  if h : (compose_all s).size ≤ s.size then
    (compose_closure_eq s).symm ▸ (ite_eq_left h).symm ▸ S
  else
    (compose_closure_eq s).symm ▸ (ite_eq_right h).symm ▸
      syms_compose_closure _ (allPerm_compose_all hs) (syms_compose_all hs S)
termination_by (List.range n).permutations.length - s.size
decreasing_by
  have := size_le_of_allPerm (allPerm_compose_all hs)
  omega

theorem subset_compose_all {s: Std.HashSet Perm} {p: Perm} (hp: p ∈ s) : p ∈ compose_all s :=
  mem_compose_all.mpr (Or.inl hp)

theorem subset_compose_closure {n: ℕ} (s: Std.HashSet Perm) (hs: AllPerm n s) {p: Perm} (hp: p ∈ s) :
    p ∈ compose_closure s := by
  rw [compose_closure_eq]
  split
  · exact hp
  · exact subset_compose_closure _ (allPerm_compose_all hs) (subset_compose_all hp)
termination_by (List.range n).permutations.length - s.size
decreasing_by
  have := size_le_of_allPerm (allPerm_compose_all hs)
  omega

theorem subset_of_size_le {s t: Std.HashSet Perm} (hst: ∀ p ∈ s, p ∈ t) (hsize: t.size ≤ s.size) :
    ∀ p ∈ t, p ∈ s := by
  have hsub : s.toList.Subperm t.toList :=
    (nodup_toList s).subperm (fun p hp => Std.HashSet.mem_toList.mpr (hst p (Std.HashSet.mem_toList.mp hp)))
  have hperm := hsub.perm_of_length_le (by simpa [Std.HashSet.length_toList] using hsize)
  intro p hp
  exact Std.HashSet.mem_toList.mp (hperm.symm.subset (Std.HashSet.mem_toList.mpr hp))

-- `compose_closure` only stops once its result is closed under `compose`.
theorem closed_compose_closure {n: ℕ} (s: Std.HashSet Perm) (hs: AllPerm n s) :
    ∀ a ∈ compose_closure s, ∀ b ∈ compose_closure s, compose a b ∈ compose_closure s := by
  rw [compose_closure_eq]
  split
  · rename_i h
    intro a ha b hb
    apply subset_of_size_le (fun p hp => subset_compose_all hp) h
    exact mem_compose_all.mpr (Or.inr ⟨a, Std.HashSet.mem_toList.mpr ha, b, Std.HashSet.mem_toList.mpr hb, rfl⟩)
  · exact closed_compose_closure _ (allPerm_compose_all hs)
termination_by (List.range n).permutations.length - s.size
decreasing_by
  have := size_le_of_allPerm (allPerm_compose_all hs)
  omega

end Slotted
