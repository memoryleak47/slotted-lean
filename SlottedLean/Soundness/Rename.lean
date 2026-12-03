module

public import SlottedLean.Soundness.Defs

@[expose] public section

/-! Renaming lemmas.

The central notion is `Irr input t S`: renamings agreeing on the slots `S` yield provably equal versions of `t`.
In other words, only the slots `S` of `t` matter (up to `Proof`). -/

namespace Slotted

variable {input: Input}

/-! ## Slots -/

-- All slots of a term (free and bound), as a list.
def all_slots : Term → List Slot
  | Term.Var v => [v]
  | Term.Bind v t => v :: all_slots t
  | Term.App _ args => args.attach.flatMap fun ⟨t, _⟩ => all_slots t

theorem mem_slots_iff {s: Slot} : (t: Term) → (s ∈ slots t ↔ s ∈ all_slots t)
  | Term.Var v => by simp [slots, all_slots]
  | Term.Bind v t => by simp [slots, all_slots, mem_slots_iff t]
  | Term.App f args => by
    simp only [slots, all_slots, Set.mem_iUnion, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists, exists_prop]
    constructor
    · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (mem_slots_iff x).1 h⟩
    · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (mem_slots_iff x).2 h⟩

-- A slot not occuring in `l`.
def fresh (l: List Slot) : Slot := l.sum + 1

theorem fresh_not_mem (l: List Slot) : fresh l ∉ l := by
  intro h
  have := List.le_sum_of_mem h
  simp [fresh] at this

/-! ## Renamings -/

theorem flip_apply (a b s: Slot) : flip a b s = if s = a then b else if s = b then a else s := rfl

theorem rename_var (m: Renaming) (v: Slot) : rename m (Term.Var v) = Term.Var (m v) := by simp [rename]
theorem rename_bind (m: Renaming) (v: Slot) (b: Term) :
    rename m (Term.Bind v b) = Term.Bind (m v) (rename m b) := by simp [rename]
theorem rename_app (m: Renaming) (f: String) (args: List Term) :
    rename m (Term.App f args) = Term.App f (args.map (rename m ·)) := by simp [rename]

theorem rename_trans (a b: Renaming) : (t: Term) → rename (a.trans b) t = rename b (rename a t)
  | Term.Var v => by simp [rename]
  | Term.Bind v t => by simp [rename, rename_trans a b t]
  | Term.App f args => by
    simp only [rename, List.map_map, Term.App.injEq, true_and]
    apply List.map_congr_left
    intro t ht
    exact rename_trans a b t

theorem extend_apply : (src tgt: List Slot) → src.Nodup → tgt.Nodup → (hlen: src.length = tgt.length) →
    ∀ i (h: i < src.length), Renaming.extend src tgt src[i] = tgt[i]
  | [], _, _, _, _, i, h => absurd h (by simp)
  | s :: ss, [], _, _, hlen, _, _ => absurd hlen (by simp)
  | s :: ss, t :: ts, hs, ht, hlen, i, h => by
    simp only [List.nodup_cons] at hs ht
    have hlen' : ss.length = ts.length := by simpa using hlen
    have ih := extend_apply ss ts hs.2 ht.2 hlen'
    simp only [Renaming.extend, Equiv.trans_apply]
    cases i with
    | zero => simp [flip_apply]
    | succ i =>
      have hi : i < ss.length := by simpa using h
      simp only [List.getElem_cons_succ]
      rw [ih i hi, flip_apply]
      have h1 : ts[i] ≠ (Renaming.extend ss ts) s := by
        rw [← ih i hi]
        intro heq
        exact hs.1 ((Renaming.extend ss ts).injective heq ▸ List.getElem_mem hi)
      have h2 : ts[i] ≠ t := fun heq => ht.1 (heq ▸ List.getElem_mem _)
      simp [h1, h2]

-- The renaming used by `inst` maps position `j` to `args[j]`.
theorem extend_range_apply {args: List Slot} (hargs: args.Nodup) {j: ℕ} (hj: j < args.length) :
    Renaming.extend (List.range args.length) args j = args[j] := by
  have := extend_apply (List.range args.length) args List.nodup_range hargs (by simp) j (by simpa using hj)
  simpa using this

/-! ## Irrelevance -/

-- Renamings agreeing on `S` yield provably equal versions of `t`.
def Irr (input: Input) (t: Term) (S: List Slot) : Type :=
  ∀ m m' : Renaming, (∀ s ∈ S, m s = m' s) → Proof input (rename m t) (rename m' t)

def Irr.mono {t: Term} {S S': List Slot} (I: Irr input t S) (h: ∀ s ∈ S, s ∈ S') : Irr input t S' :=
  fun m m' hm => I m m' (fun s hs => hm s (h s hs))

def irr_var (v: Slot) : Irr input (Term.Var v) [v] := fun m m' hm => by
  have h : m v = m' v := hm v (by simp)
  rw [rename_var, rename_var, h]
  exact Proof.Refl _

def irr_list {S: List Slot} : (args: List Term) → (∀ t ∈ args, Irr input t S) →
    ∀ m m' : Renaming, (∀ s ∈ S, m s = m' s) →
    ProofList input (args.map (rename m ·)) (args.map (rename m' ·))
  | [], _, _, _, _ => ProofList.nil
  | t :: ts, h, m, m', hm =>
    ProofList.cons (h t List.mem_cons_self m m' hm)
      (irr_list ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) m m' hm)

def irr_app {S: List Slot} (f: String) (args: List Term) (h: ∀ t ∈ args, Irr input t S) :
    Irr input (Term.App f args) S :=
  fun m m' hm => by
    rw [rename_app, rename_app]
    exact Proof.CongApp f (irr_list args h m m' hm)

-- Renaming the bound slot of a binder doesn't matter, by alpha-equivalence.
def irr_bind {S: List Slot} (v: Slot) (b: Term) (I: Irr input b S) :
    Irr input (Term.Bind v b) (S.filter (· ≠ v)) := fun m m' hm =>
  let L := all_slots (rename m b) ++ all_slots (rename m' b) ++ S.map m ++ [m v, m' v]
  let z := fresh L
  have hz : z ∉ L := fresh_not_mem L
  have hz1 : z ∉ slots (rename m b) := fun h => hz (by
    simp only [L, List.mem_append]; exact Or.inl (Or.inl (Or.inl ((mem_slots_iff _).1 h))))
  have hz2 : z ∉ slots (rename m' b) := fun h => hz (by
    simp only [L, List.mem_append]; exact Or.inl (Or.inl (Or.inr ((mem_slots_iff _).1 h))))
  -- rename the binder to `z` on both sides.
  let p1 := Proof.AlphaEquiv (input := input) (m v) z (rename m b) hz1
  let p2 := Proof.AlphaEquiv (input := input) (m' v) z (rename m' b) hz2
  let ρ := m.trans (flip (m v) z)
  let ρ' := m'.trans (flip (m' v) z)
  have hagree : ∀ s ∈ S, ρ s = ρ' s := by
    intro s hs
    simp only [ρ, ρ', Equiv.trans_apply, flip_apply]
    by_cases hsv : s = v
    · subst hsv; simp
    · have hms : m s = m' s := hm s (by simp [hs, hsv])
      have hzs : m s ≠ z := fun h => hz (by
        rw [← h]; simp only [L, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨s, hs, rfl⟩))
      have h1 : m s ≠ m v := fun h => hsv (m.injective h)
      have h2 : m' s ≠ m' v := fun h => hsv (m'.injective h)
      rw [← hms] at h2 ⊢
      simp [h1, h2, hzs]
  let q : Proof input (rename ρ b) (rename ρ' b) := I ρ ρ' hagree
  let q : Proof input (rename (flip (m v) z) (rename m b)) (rename (flip (m' v) z) (rename m' b)) := by
    rw [← rename_trans, ← rename_trans]; exact q
  by
    rw [rename_bind, rename_bind]
    exact Proof.Trans _ _ _ p1 (Proof.Trans _ _ _ (Proof.CongBind z _ _ q) (Proof.Sym _ _ p2))

-- Instantiating a representative whose only relevant slots are its positions.
def irr_inst {rep: Term} {args: List Slot} (hargs: args.Nodup) (I: Irr input rep (List.range args.length)) :
    Irr input (inst rep args) args := fun m m' hm => by
  simp only [inst, ← rename_trans]
  apply I
  intro j hj
  simp only [List.mem_range] at hj
  simp only [Equiv.trans_apply, extend_range_apply hargs hj]
  exact hm _ (List.getElem_mem hj)

-- Renaming an instantiated representative is the same as instantiating with renamed args.
def inst_rename {rep: Term} {args: List Slot} (hargs: args.Nodup) (I: Irr input rep (List.range args.length))
    (m: Renaming) : Proof input (rename m (inst rep args)) (inst rep (args.map m)) := by
  have hargs' : (args.map m).Nodup := hargs.map m.injective
  simp only [inst, ← rename_trans, List.length_map]
  apply I
  intro j hj
  simp only [List.mem_range] at hj
  have h' := extend_range_apply hargs' (j := j) (by simpa using hj)
  simp only [List.length_map] at h'
  simp only [Equiv.trans_apply, extend_range_apply hargs hj, h', List.getElem_map]

end Slotted
