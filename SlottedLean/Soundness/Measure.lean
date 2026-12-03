module

public import SlottedLean.Soundness.Find

@[expose] public section

/-! The termination measure of rebuilding: lexicographically
(number of leaders, total arity of leaders, total number of missing symmetries of leaders). -/

namespace Slotted

def SlottedEGraph.is_leader (eg: SlottedEGraph) (i: Id) : Prop := (eg.cls i).leader.id = i

instance (eg: SlottedEGraph) (i: Id) : Decidable (eg.is_leader i) := by
  unfold SlottedEGraph.is_leader; infer_instance

def μ1 (eg: SlottedEGraph) : ℕ := ∑ i ∈ Finset.range eg.num_classes, if eg.is_leader i then 1 else 0
def μ2 (eg: SlottedEGraph) : ℕ := ∑ i ∈ Finset.range eg.num_classes, if eg.is_leader i then eg.arity i else 0
def μ3 (eg: SlottedEGraph) : ℕ := ∑ i ∈ Finset.range eg.num_classes,
  if eg.is_leader i then (eg.arity i).factorial - (eg.cls i).group.perms.size else 0

def μ (eg: SlottedEGraph) : ℕ × ℕ × ℕ := (μ1 eg, μ2 eg, μ3 eg)

def MLt (a b: ℕ × ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))
def MLe (a b: ℕ × ℕ × ℕ) : Prop := a = b ∨ MLt a b

theorem MLt.trans {a b c: ℕ × ℕ × ℕ} (h1: MLt a b) (h2: MLt b c) : MLt a c := by
  unfold MLt at *; omega
theorem MLt.trans_le {a b c: ℕ × ℕ × ℕ} (h1: MLt a b) (h2: MLe b c) : MLt a c := by
  rcases h2 with rfl | h2
  · exact h1
  · exact h1.trans h2
theorem MLe.trans_lt {a b c: ℕ × ℕ × ℕ} (h1: MLe a b) (h2: MLt b c) : MLt a c := by
  rcases h1 with rfl | h1
  · exact h2
  · exact h1.trans h2
theorem MLe.trans {a b c: ℕ × ℕ × ℕ} (h1: MLe a b) (h2: MLe b c) : MLe a c := by
  rcases h1 with rfl | h1
  · exact h2
  · exact Or.inr (h1.trans_le h2)
theorem MLe.refl (a: ℕ × ℕ × ℕ) : MLe a a := Or.inl rfl

theorem MLt.lex {a b: ℕ × ℕ × ℕ} (h: MLt a b) : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) a b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [Prod.lex_def]
  unfold MLt at h
  simp only at h
  omega

-- Changing a function at a single point `j` of the range.
theorem sum_update {N j: ℕ} (hj: j < N) {f g: ℕ → ℕ} (h: ∀ i < N, i ≠ j → g i = f i) :
    (∑ i ∈ Finset.range N, g i) + f j = (∑ i ∈ Finset.range N, f i) + g j := by
  have hj' : j ∈ Finset.range N := Finset.mem_range.mpr hj
  rw [← Finset.add_sum_erase _ f hj', ← Finset.add_sum_erase _ g hj']
  have : ∑ i ∈ (Finset.range N).erase j, g i = ∑ i ∈ (Finset.range N).erase j, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_erase, Finset.mem_range] at hi
    exact h i hi.2 hi.1
  rw [this]; omega

/-! ## `find` yields leaders -/

theorem find_leader {eg: SlottedEGraph} (hwf: WF eg) (x: AppliedId) (hx: Valid eg x) :
    eg.is_leader (eg.uf.find x).id := by
  by_cases h : x.id = (eg.cls x.id).leader.id
  · rw [find_self h]; exact h.symm
  · rw [find_step h]
    exact find_leader hwf _ (valid_apply_uf_entry hwf hx)
termination_by (eg.arity x.id, x.id)
decreasing_by exact find_step_decreasing hwf hx h

theorem find_args_length {eg: SlottedEGraph} (hwf: WF eg) (x: AppliedId) (hx: Valid eg x) :
    (eg.uf.find x).args.length = eg.arity (eg.uf.find x).id := (valid_find hwf x hx).2.2

end Slotted
