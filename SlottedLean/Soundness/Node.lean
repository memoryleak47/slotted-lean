module

public import SlottedLean.Soundness.Sym

@[expose] public section

/-! E-nodes: weak shapes are renamings, and renaming the term of an e-node. -/

namespace Slotted

variable {input: Input} {eg: SlottedEGraph}

/-! ## Slots of e-nodes -/

def AppliedId.map_slots (f: Slot → Slot) (x: AppliedId) : AppliedId := ⟨x.id, x.args.map f⟩

-- Renames all slots of an e-node (including the bound one).
def Node.map_slots (f: Slot → Slot) : Node → Node
  | Node.Var s => Node.Var (f s)
  | Node.Bind v x => Node.Bind (f v) (x.map_slots f)
  | Node.App g xs => Node.App g (xs.map (·.map_slots f))

theorem Node.map_slots_congr {f g: Slot → Slot} (n: Node) (h: ∀ s ∈ n.slots, f s = g s) :
    n.map_slots f = n.map_slots g := by
  cases n with
  | Var s => simp [Node.map_slots, h s (by simp [Node.slots])]
  | Bind v x =>
    simp only [Node.map_slots, AppliedId.map_slots, Node.Bind.injEq, AppliedId.mk.injEq, true_and]
    exact ⟨h v (by simp [Node.slots]), List.map_congr_left (fun s hs => h s (by simp [Node.slots, hs]))⟩
  | App f' xs =>
    simp only [Node.map_slots, Node.App.injEq, true_and]
    apply List.map_congr_left
    intro x hx
    simp only [AppliedId.map_slots, AppliedId.mk.injEq, true_and]
    exact List.map_congr_left (fun s hs => h s (by simp only [Node.slots, List.mem_flatMap]; exact ⟨x, hx, hs⟩))

/-! ## Weak shapes are renamings -/

theorem prefix_getD {S S': List Slot} (h: S <+: S') {a: ℕ} (ha: a < S.length) : S'.getD a 0 = S.getD a 0 := by
  simp [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le ha h.length_le),
    (h.getElem ha).symm]

theorem weak_shape_slot_spec (s: Slot) {seen: List Slot} (h: seen.Nodup) :
    (weak_shape_slot s seen).2.Nodup ∧ seen <+: (weak_shape_slot s seen).2 ∧
    (weak_shape_slot s seen).1 < (weak_shape_slot s seen).2.length ∧
    (weak_shape_slot s seen).2.getD (weak_shape_slot s seen).1 0 = s := by
  unfold weak_shape_slot
  split
  · rename_i i hi
    obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp hi
    exact ⟨h, List.prefix_refl _, hlt, by simp [List.getElem?_eq_getElem hlt, heq]⟩
  · rename_i hn
    have hs := List.idxOf?_eq_none_iff.mp hn
    refine ⟨?_, List.prefix_append _ _, by simp, by simp⟩
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb heq
    simp at hb
    subst hb heq
    exact hs ha

-- The step function of the fold in `weak_shape_applied_id`.
theorem weak_shape_applied_id_fold (seen0: List Slot) :
    (L A S D: List Slot) → S.Nodup → seen0 <+: S → (∀ a ∈ A, a < S.length) → A.map (S.getD · 0) = D →
    let r := L.foldl (fun (args, seen) s =>
      let (s, seen) := weak_shape_slot s seen
      (args ++ [s], seen)) (A, S)
    r.2.Nodup ∧ seen0 <+: r.2 ∧ (∀ a ∈ r.1, a < r.2.length) ∧ r.1.map (r.2.getD · 0) = D ++ L
  | [], A, S, D, h1, h2, h3, h4 => by simpa using ⟨h1, h2, h3, h4⟩
  | s :: L, A, S, D, h1, h2, h3, h4 => by
    obtain ⟨n1, p1, l1, g1⟩ := weak_shape_slot_spec s h1
    have := weak_shape_applied_id_fold seen0 L (A ++ [(weak_shape_slot s S).1]) (weak_shape_slot s S).2 (D ++ [s])
      n1 (h2.trans p1)
      (by
        intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact Nat.lt_of_lt_of_le (h3 a ha) p1.length_le
        · exact l1)
      (by
        rw [List.map_append, ← h4]
        simp only [List.map_cons, List.map_nil, g1, List.append_cancel_right_eq]
        exact List.map_congr_left (fun a ha => prefix_getD p1 (h3 a ha)))
    simpa using this

theorem weak_shape_applied_id_spec (x: AppliedId) {seen: List Slot} (h: seen.Nodup) :
    let r := weak_shape_applied_id x seen
    r.2.Nodup ∧ seen <+: r.2 ∧ (∀ a ∈ r.1.args, a < r.2.length) ∧
    r.1.args.map (r.2.getD · 0) = x.args ∧ r.1.id = x.id := by
  have := weak_shape_applied_id_fold seen x.args [] seen [] h (List.prefix_refl _) (by simp) (by simp)
  simp only [List.nil_append] at this
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, rfl⟩

theorem weak_shape_app_fold :
    (L ys: List AppliedId) → (S: List Slot) → (D: List AppliedId) → S.Nodup →
    (∀ y ∈ ys, ∀ a ∈ y.args, a < S.length) → ys.map (·.map_slots (S.getD · 0)) = D →
    let r := L.foldl (fun (xs, seen) x =>
      let (x, seen) := weak_shape_applied_id x seen
      (xs ++ [x], seen)) (ys, S)
    r.2.Nodup ∧ (∀ y ∈ r.1, ∀ a ∈ y.args, a < r.2.length) ∧ r.1.map (·.map_slots (r.2.getD · 0)) = D ++ L
  | [], ys, S, D, h1, h2, h3 => by simpa using ⟨h1, h2, h3⟩
  | x :: L, ys, S, D, h1, h2, h3 => by
    obtain ⟨n1, p1, l1, g1, i1⟩ := weak_shape_applied_id_spec x h1
    have := weak_shape_app_fold L (ys ++ [(weak_shape_applied_id x S).1]) (weak_shape_applied_id x S).2 (D ++ [x])
      n1
      (by
        intro y hy a ha
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact Nat.lt_of_lt_of_le (h2 y hy a ha) p1.length_le
        · exact l1 a ha)
      (by
        rw [List.map_append, ← h3]
        simp only [List.map_cons, List.map_nil]
        congr 1
        · apply List.map_congr_left
          intro y hy
          simp only [AppliedId.map_slots, AppliedId.mk.injEq, true_and]
          exact List.map_congr_left (fun a ha => prefix_getD p1 (h2 y hy a ha))
        · simp only [AppliedId.map_slots, g1, i1])
    simpa using this

-- The weak shape of `n` together with the slot list `seen` describes `n`:
-- dense slot `i` stands for `seen[i]`.
theorem weak_shape_spec (n: Node) :
    (weak_shape n).2.Nodup ∧ (∀ s ∈ (weak_shape n).1.slots, s < (weak_shape n).2.length) ∧
    (weak_shape n).1.map_slots ((weak_shape n).2.getD · 0) = n := by
  cases n with
  | Var s => simp [weak_shape, Node.slots, Node.map_slots]
  | Bind v x =>
    obtain ⟨n1, p1, l1, g1, i1⟩ := weak_shape_applied_id_spec x (List.nodup_singleton v)
    have h0 : 0 < (weak_shape_applied_id x [v]).2.length := Nat.lt_of_lt_of_le (by simp) p1.length_le
    refine ⟨n1, ?_, ?_⟩
    · intro s hs
      simp only [weak_shape, Node.slots, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact h0
      · exact l1 s hs
    · simp only [weak_shape, Node.map_slots, AppliedId.map_slots, g1, i1, prefix_getD p1 (by simp : 0 < [v].length)]
      simp
  | App f xs =>
    have := weak_shape_app_fold xs [] [] [] List.nodup_nil (by simp) (by simp)
    simp only [List.nil_append] at this
    refine ⟨this.1, ?_, ?_⟩
    · intro s hs
      simp only [weak_shape, Node.slots, List.mem_flatMap] at hs
      obtain ⟨y, hy, hs⟩ := hs
      exact this.2.1 y hy s hs
    · simp only [weak_shape, Node.map_slots]
      exact congrArg _ this.2.2

/-! ## Weak shapes use all their dense slots -/

theorem weak_shape_slot_surj (s: Slot) (seen: List Slot) :
    ∀ i < (weak_shape_slot s seen).2.length, i < seen.length ∨ i = (weak_shape_slot s seen).1 := by
  intro i hi
  unfold weak_shape_slot at hi ⊢
  split at hi
  · exact Or.inl hi
  · rename_i hn
    simp only [hn, List.length_append, List.length_singleton] at hi ⊢
    omega

theorem weak_shape_applied_id_fold_surj (seen0: List Slot) :
    (L A S: List Slot) → (∀ i < S.length, i < seen0.length ∨ i ∈ A) →
    let r := L.foldl (fun (args, seen) s =>
      let (s, seen) := weak_shape_slot s seen
      (args ++ [s], seen)) (A, S)
    ∀ i < r.2.length, i < seen0.length ∨ i ∈ r.1
  | [], A, S, h => by simpa using h
  | s :: L, A, S, h => by
    have := weak_shape_applied_id_fold_surj seen0 L (A ++ [(weak_shape_slot s S).1]) (weak_shape_slot s S).2
      (by
        intro i hi
        rcases weak_shape_slot_surj s S i hi with hi | hi
        · rcases h i hi with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [h])
        · exact Or.inr (by simp [hi]))
    simpa using this

theorem weak_shape_applied_id_surj (x: AppliedId) (seen: List Slot) :
    ∀ i < (weak_shape_applied_id x seen).2.length, i < seen.length ∨ i ∈ (weak_shape_applied_id x seen).1.args := by
  have := weak_shape_applied_id_fold_surj seen x.args [] seen (fun i hi => Or.inl hi)
  exact this

theorem weak_shape_app_fold_surj :
    (L ys: List AppliedId) → (S: List Slot) → (∀ i < S.length, ∃ y ∈ ys, i ∈ y.args) →
    let r := L.foldl (fun (xs, seen) x =>
      let (x, seen) := weak_shape_applied_id x seen
      (xs ++ [x], seen)) (ys, S)
    ∀ i < r.2.length, ∃ y ∈ r.1, i ∈ y.args
  | [], ys, S, h => by simpa using h
  | x :: L, ys, S, h => by
    have := weak_shape_app_fold_surj L (ys ++ [(weak_shape_applied_id x S).1]) (weak_shape_applied_id x S).2
      (by
        intro i hi
        rcases weak_shape_applied_id_surj x S i hi with hi | hi
        · obtain ⟨y, hy, hiy⟩ := h i hi
          exact ⟨y, by simp [hy], hiy⟩
        · exact ⟨_, by simp, hi⟩)
    simpa using this

-- Every dense slot of a weak shape occurs in it.
theorem weak_shape_surj (n: Node) : ∀ i < (weak_shape n).2.length, i ∈ (weak_shape n).1.slots := by
  cases n with
  | Var s => intro i hi; simp_all [weak_shape, Node.slots]
  | Bind v x =>
    intro i hi
    simp only [weak_shape] at hi ⊢
    rcases weak_shape_applied_id_surj x [v] i hi with hi | hi
    · simp at hi; simp [Node.slots, hi]
    · simp [Node.slots, hi]
  | App f xs =>
    intro i hi
    have := weak_shape_app_fold_surj xs [] [] (by simp) i hi
    simp only [weak_shape, Node.slots, List.mem_flatMap]
    exact this

-- Two slot lists of the same weak shape have the same length.
theorem weak_shape_length_le {v v': Node} (h: (weak_shape v).1 = (weak_shape v').1) :
    (weak_shape v).2.length ≤ (weak_shape v').2.length := by
  rcases Nat.eq_zero_or_pos (weak_shape v).2.length with h0 | h0
  · omega
  · have hs : (weak_shape v).2.length - 1 ∈ (weak_shape v').1.slots :=
      h ▸ weak_shape_surj v _ (Nat.sub_lt h0 Nat.one_pos)
    have hb : (weak_shape v).2.length - 1 < (weak_shape v').2.length := (weak_shape_spec v').2.1 _ hs
    omega

theorem weak_shape_length_eq {v v': Node} (h: (weak_shape v).1 = (weak_shape v').1) :
    (weak_shape v).2.length = (weak_shape v').2.length :=
  Nat.le_antisymm (weak_shape_length_le h) (weak_shape_length_le h.symm)

end Slotted
