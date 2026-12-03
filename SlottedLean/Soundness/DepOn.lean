module

public import SlottedLean.Soundness.Sym

@[expose] public section

/-! `DepOn`: an e-class only depends on some of its positions.

This justifies shrinking: positions on which an e-class doesn't depend can be removed. -/

namespace Slotted

variable {input: Input}

-- Instances of `rep` (with arity `n`) that agree on the positions `P` are provably equal.
def DepOn (input: Input) (rep: Term) (n: ℕ) (P: List ℕ) : Type :=
  ∀ a b : List Slot, a.Nodup → b.Nodup → a.length = n → b.length = n →
    (∀ p ∈ P, a.getD p 0 = b.getD p 0) → Proof input (inst rep a) (inst rep b)

def DepOn.mono {rep: Term} {n: ℕ} {P P': List ℕ} (D: DepOn input rep n P) (h: ∀ p ∈ P, p ∈ P') :
    DepOn input rep n P' :=
  fun a b ha hb hla hlb hab => D a b ha hb hla hlb (fun p hp => hab p (h p hp))

/-! ## Fresh slots -/

theorem lt_fresh {l: List Slot} {s: Slot} (h: s ∈ l) : s < fresh l :=
  Nat.lt_succ_of_le (List.le_sum_of_mem h)

-- A list of length `n` without duplicates, built position-wise.
theorem nodup_range_map {n: ℕ} {f: ℕ → ℕ} (h: ∀ i < n, ∀ j < n, f i = f j → i = j) :
    ((List.range n).map f).Nodup := by
  apply List.nodup_range.map_on
  intro i hi j hj e
  simp only [List.mem_range] at hi hj
  exact h i hi j hj e

theorem getD_range_map {n: ℕ} {f: ℕ → Slot} {i: ℕ} (hi: i < n) : ((List.range n).map f).getD i 0 = f i := by
  simp [List.getElem?_eq_getElem (by simpa using hi : i < ((List.range n).map f).length)]

theorem getD_inj {a: List Slot} (ha: a.Nodup) {i j: ℕ} (hi: i < a.length) (hj: j < a.length)
    (e: a.getD i 0 = a.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at e
  exact (ha.getElem_inj_iff).mp e

theorem getD_mem {a: List Slot} {i: ℕ} (hi: i < a.length) : a.getD i 0 ∈ a := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

/-! ## Intersections -/

theorem inter_nodup1 {a: List ℕ} {n F: ℕ} (P: List ℕ) (ha: a.Nodup) (hla: a.length = n)
    (hFa: ∀ i < n, a.getD i 0 < F) : ((List.range n).map (fun i => if i ∈ P then a.getD i 0 else F + i)).Nodup :=
  nodup_range_map (fun i hi j hj e => by
    have h1 := hFa i hi; have h2 := hFa j hj
    beta_reduce at e
    split at e <;> split at e
    · exact getD_inj ha (hla ▸ hi) (hla ▸ hj) e
    · omega
    · omega
    · omega)

theorem inter_nodup2 {b: List ℕ} {n F: ℕ} (P Q: List ℕ) (hb: b.Nodup) (hlb: b.length = n)
    (hFb: ∀ i < n, b.getD i 0 < F) :
    ((List.range n).map (fun i => if i ∈ Q ∧ i ∉ P then F + i else b.getD i 0)).Nodup :=
  nodup_range_map (fun i hi j hj e => by
    have h1 := hFb i hi; have h2 := hFb j hj
    beta_reduce at e
    split at e <;> split at e
    · omega
    · omega
    · omega
    · exact getD_inj hb (hlb ▸ hi) (hlb ▸ hj) e)

-- Depending only on `P` and only on `Q` means depending only on their intersection.
def DepOn.inter {rep: Term} {n: ℕ} {P Q: List ℕ} (DP: DepOn input rep n P) (DQ: DepOn input rep n Q)
    (hP: ∀ p ∈ P, p < n) (hQ: ∀ q ∈ Q, q < n) :
    DepOn input rep n (P.filter (· ∈ Q)) := fun a b ha hb hla hlb hab =>
  let F := fresh (a ++ b)
  have hFa : ∀ i < n, a.getD i 0 < F := fun i hi =>
    lt_fresh (List.mem_append_left _ (getD_mem (hla ▸ hi : i < a.length)))
  have hFb : ∀ i < n, b.getD i 0 < F := fun i hi =>
    lt_fresh (List.mem_append_right _ (getD_mem (hlb ▸ hi : i < b.length)))
  have hab' : ∀ i ∈ P, i ∈ Q → a.getD i 0 = b.getD i 0 := fun i hPi hQi => hab i (by simp [hPi, hQi])
  -- `a1` agrees with `a` on `P`, and is fresh elsewhere.
  let f1 := fun i => if i ∈ P then a.getD i 0 else F + i
  -- `a2` agrees with `a1` on `Q`, and with `b` elsewhere.
  let f2 := fun i => if i ∈ Q ∧ i ∉ P then F + i else b.getD i 0
  let a1 := (List.range n).map f1
  let a2 := (List.range n).map f2
  have n1 : a1.Nodup := inter_nodup1 P ha hla hFa
  have n2 : a2.Nodup := inter_nodup2 P Q hb hlb hFb
  have l1 : a1.length = n := by simp [a1]
  have l2 : a2.length = n := by simp [a2]
  -- `a ~ a1` (agree on `P`), `a1 ~ a2` (agree on `Q`), `a2 ~ b` (agree on `P`).
  let p1 := DP a a1 ha n1 hla l1 (fun p hp => by
    simp only [a1, getD_range_map (hP p hp), f1, ite_eq_left hp])
  let p2 := DQ a1 a2 n1 n2 l1 l2 (fun q hq => by
    simp only [a1, a2, getD_range_map (hQ q hq), f1, f2]
    by_cases hqP : q ∈ P
    · have := hab' q hqP hq
      simp [hqP]
      simpa using this
    · simp [hqP, hq])
  let p3 := DP a2 b n2 hb l2 hlb (fun p hp => by
    simp only [a2, getD_range_map (hP p hp), f2]
    simp [hp])
  Proof.Trans _ _ _ p1 (Proof.Trans _ _ _ p2 p3)

/-! ## Relation to `Irr` -/

def depOn_of_irr {rep: Term} {n: ℕ} {P: List ℕ} (I: Irr input rep P) (hP: ∀ p ∈ P, p < n) :
    DepOn input rep n P := fun a b ha hb hla hlb hab =>
  I _ _ (fun p hp => by
    have hpa : p < a.length := hla ▸ hP p hp
    have hpb : p < b.length := hlb ▸ hP p hp
    rw [extend_range_apply ha hpa, extend_range_apply hb hpb, ← List.getD_eq_getElem _ 0 hpa,
      ← List.getD_eq_getElem _ 0 hpb]
    exact hab p hp)

-- Renaming `rep` by `m` is instantiating it with `m` applied to the positions.
def rename_as_inst {rep: Term} {n: ℕ} (I: Irr input rep (List.range n)) (m: Renaming) :
    Proof input (rename m rep) (inst rep ((List.range n).map m)) :=
  I _ _ (fun j hj => by
    have hj' : j < ((List.range n).map m).length := by simpa using hj
    rw [extend_range_apply ((List.nodup_range).map m.injective) hj']
    simp)

def irr_of_depOn {rep: Term} {n: ℕ} {P: List ℕ} (I: Irr input rep (List.range n)) (D: DepOn input rep n P)
    (hP: ∀ p ∈ P, p < n) : Irr input rep P := fun m m' hm =>
  let p := D ((List.range n).map m) ((List.range n).map m') ((List.nodup_range).map m.injective)
    ((List.nodup_range).map m'.injective) (by simp) (by simp) (fun p hp => by
      rw [getD_range_map (hP p hp), getD_range_map (hP p hp)]; exact hm p hp)
  Proof.Trans _ _ _ (rename_as_inst I m) (Proof.Trans _ _ _ p (Proof.Sym _ _ (rename_as_inst I m')))

/-! ## Symmetries move dependencies -/

-- If `rep` only depends on `P`, and `σ` is a symmetry, then it only depends on `σ(P)` as well.
def DepOn.sym {rep: Term} {n: ℕ} {P: List ℕ} {σ: Perm} (D: DepOn input rep n P) (hP: ∀ p ∈ P, p < n)
    (hσ: IsPerm n σ) (S: Sym input rep n σ) : DepOn input rep n (P.map (σ.getD · 0)) :=
  fun a b ha hb hla hlb hab =>
    have hlt : ∀ k < n, σ.getD k 0 < n := fun k hk => by
      rw [List.getD_eq_getElem _ _ (hσ.length ▸ hk)]; exact hσ.lt (List.getElem_mem _)
    have hvar : ∀ (c: List Slot), c.length = n → ∀ k < n, (σ.map (c.getD · 0)).getD k 0 = c.getD (σ.getD k 0) 0 :=
      fun c _ k hk => by
        have hk' : k < σ.length := hσ.length ▸ hk
        simp [List.getElem?_eq_getElem hk', List.getD_eq_getElem _ _ hk']
    let q := D (σ.map (a.getD · 0)) (σ.map (b.getD · 0)) (hσ.variant_nodup ha hla) (hσ.variant_nodup hb hlb)
      hσ.variant_length hσ.variant_length (fun p hp => by
        rw [hvar a hla p (hP p hp), hvar b hlb p (hP p hp)]
        exact hab _ (List.mem_map_of_mem hp))
    Proof.Trans _ _ _ (S a ha hla) (Proof.Trans _ _ _ q (Proof.Sym _ _ (S b hb hlb)))

-- Intersects the dependencies `P` with all their images under the symmetries `σs`.
def DepOn.sym_all {rep: Term} {n: ℕ} {K: List ℕ} (D: DepOn input rep n K) (hK: ∀ p ∈ K, p < n)
    (σs: List Perm) (hσs: ∀ σ ∈ σs, IsPerm n σ) (S: ∀ σ ∈ σs, Sym input rep n σ) :
    (P: List ℕ) → (∀ p ∈ P, p < n) → DepOn input rep n P →
    DepOn input rep n (σs.foldl (fun acc σ => acc.filter (· ∈ K.map (σ.getD · 0))) P) :=
  match σs with
  | [] => fun _ _ DP => DP
  | σ :: σs => fun P hP DP =>
    have hσ := hσs σ List.mem_cons_self
    have hKσ : ∀ q ∈ K.map (σ.getD · 0), q < n := by
      intro q hq
      simp only [List.mem_map] at hq
      obtain ⟨k, hk, rfl⟩ := hq
      rw [List.getD_eq_getElem _ _ (hσ.length ▸ hK k hk)]; exact hσ.lt (List.getElem_mem _)
    DepOn.sym_all D hK σs (fun τ h => hσs τ (List.mem_cons_of_mem _ h)) (fun τ h => S τ (List.mem_cons_of_mem _ h))
      (P.filter (· ∈ K.map (σ.getD · 0)))
      (fun p hp => hP p (List.mem_filter.mp hp).1)
      (DP.inter (D.sym hK hσ (S σ List.mem_cons_self)) hP hKσ)

/-! ## Dependencies from proofs -/

theorem extend_append_left {src src' tgt tgt': List Slot} (hs: (src ++ src').Nodup) (ht: (tgt ++ tgt').Nodup)
    (hl: src.length = tgt.length) (hl': src'.length = tgt'.length) {i: ℕ} (hi: i < src.length) :
    Renaming.extend (src ++ src') (tgt ++ tgt') src[i] = tgt[i] := by
  have := extend_apply (src ++ src') (tgt ++ tgt') hs ht (by simp [hl, hl']) i (by simp; omega)
  simpa [List.getElem_append_left hi, List.getElem_append_left (hl ▸ hi)] using this

theorem extend_append_right {src src' tgt tgt': List Slot} (hs: (src ++ src').Nodup) (ht: (tgt ++ tgt').Nodup)
    (hl: src.length = tgt.length) (hl': src'.length = tgt'.length) {j: ℕ} (hj: j < src'.length) :
    Renaming.extend (src ++ src') (tgt ++ tgt') src'[j] = tgt'[j] := by
  have := extend_apply (src ++ src') (tgt ++ tgt') hs ht (by simp [hl, hl']) (src.length + j) (by simp; omega)
  simpa [List.getElem_append_right (Nat.le_add_right _ _), hl] using this

-- If `x` is provably equal to a term `T` only depending on the slots `keep`,
-- then the e-class of `x` only depends on the positions of `x` holding slots of `keep`.
def depOn_of_proof {rep: Term} {n: ℕ} (I: Irr input rep (List.range n)) {x: List Slot} (hx: x.Nodup)
    (hlen: x.length = n) {T: Term} {keep: List Slot} (hT: Irr input T keep) (p: Proof input (inst rep x) T) :
    DepOn input rep n ((List.range n).filter (fun i => x.getD i 0 ∈ keep)) := fun a b ha hb hla hlb hab =>
  let extra := (keep.filter (· ∉ x)).dedup
  let F := fresh (a ++ b)
  let freshs := (List.range extra.length).map (F + ·)
  have hsrc : (x ++ extra).Nodup := by
    rw [List.nodup_append]
    refine ⟨hx, List.nodup_dedup _, ?_⟩
    intro s hs t ht e
    subst e
    simp [extra] at ht
    exact ht.2 hs
  have hfa : ∀ s ∈ a, s < F := fun s hs => lt_fresh (List.mem_append_left _ hs)
  have hfb : ∀ s ∈ b, s < F := fun s hs => lt_fresh (List.mem_append_right _ hs)
  have hfr : freshs.Nodup := (List.nodup_range).map (fun i j h => by simpa using h)
  have hmem_fr : ∀ s ∈ freshs, F ≤ s := fun s hs => by
    simp only [freshs, List.mem_map] at hs; obtain ⟨i, -, rfl⟩ := hs; exact Nat.le_add_right _ _
  have htgt : ∀ c, c.Nodup → (∀ s ∈ c, s < F) → (c ++ freshs).Nodup := fun c hc hcF => by
    rw [List.nodup_append]
    refine ⟨hc, hfr, ?_⟩
    intro s hs t ht e
    have h1 := hcF s hs; have h2 := hmem_fr t ht; subst e
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)
  let m := Renaming.extend (x ++ extra) (a ++ freshs)
  let m' := Renaming.extend (x ++ extra) (b ++ freshs)
  have hl1 : x.length = a.length := hlen.trans hla.symm
  have hl1' : x.length = b.length := hlen.trans hlb.symm
  have hl2 : extra.length = freshs.length := by simp [freshs]
  have hxa : x.map m = a := by
    apply List.ext_getElem (by simp [hl1])
    intro i h1 h2
    simp only [List.getElem_map]
    exact extend_append_left hsrc (htgt a ha hfa) hl1 hl2 (by simpa using h1)
  have hxb : x.map m' = b := by
    apply List.ext_getElem (by simp [hl1'])
    intro i h1 h2
    simp only [List.getElem_map]
    exact extend_append_left hsrc (htgt b hb hfb) hl1' hl2 (by simpa using h1)
  have hagree : ∀ s ∈ keep, m s = m' s := by
    intro s hs
    by_cases hsx : s ∈ x
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsx
      rw [extend_append_left hsrc (htgt a ha hfa) hl1 hl2 hi, extend_append_left hsrc (htgt b hb hfb) hl1' hl2 hi]
      have := hab i (by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hlen ▸ hi, by rw [List.getD_eq_getElem _ _ hi]; exact hs⟩)
      rwa [List.getD_eq_getElem _ _ (hl1 ▸ hi), List.getD_eq_getElem _ _ (hl1' ▸ hi)] at this
    · have hse : s ∈ extra := by simp [extra, hs, hsx]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hse
      rw [extend_append_right hsrc (htgt a ha hfa) hl1 hl2 hj, extend_append_right hsrc (htgt b hb hfb) hl1' hl2 hj]
  have I' : Irr input rep (List.range x.length) := hlen ▸ I
  -- `a = x.map m ~ rename m (inst x) ~ rename m T ~ rename m' T ~ rename m' (inst x) ~ x.map m' = b`
  let q1 := Proof.Sym _ _ (inst_rename hx I' m)
  let q2 := Proof.Rename _ _ m p
  let q3 := hT m m' hagree
  let q4 := Proof.Rename _ _ m' (Proof.Sym _ _ p)
  let q5 := inst_rename hx I' m'
  let r := Proof.Trans _ _ _ q1 (Proof.Trans _ _ _ q2 (Proof.Trans _ _ _ q3 (Proof.Trans _ _ _ q4 q5)))
  by rw [← hxa, ← hxb]; exact r

end Slotted
