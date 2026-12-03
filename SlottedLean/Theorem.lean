module

public import Mathlib
public import SlottedLean.Types
public import SlottedLean.EGraph
public import SlottedLean.Soundness.Main
public import SlottedLean.Completeness.Main

@[expose] public section

namespace Slotted

def SlottedSoundness (input: Input) (x y: Term) (H: term_is_eq (equate_all input) x y) : Proof input x y :=
  term_is_eq_sound (sound_equate_all input).1 (sound_equate_all input).2 H
theorem SlottedCompleteness (input: Input) (x y: Term) (p: Proof input x y): term_is_eq (equate_all input) x y :=
  term_is_eq_complete input x y p

theorem SlottedEquivalence (input: Input) : ∀ x y, term_is_eq (equate_all input) x y <-> Nonempty (Proof input x y) := by
  intros x y
  constructor
  · intros A
    apply Nonempty.intro (SlottedSoundness input x y A)
  · intros A
    obtain ⟨a⟩ := A
    apply (SlottedCompleteness input x y a)

end Slotted
