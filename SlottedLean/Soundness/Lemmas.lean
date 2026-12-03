module

public import SlottedLean.Soundness.AddTerm
public import SlottedLean.Soundness.Rebuild

@[expose] public section

/-! The core preservation lemmas of the soundness proof. -/

namespace Slotted

variable {input: Input}

/-! ## Empty e-graph -/

theorem num_classes_empty : empty_SlottedEGraph.num_classes = 0 := rfl

theorem wf_empty : WF empty_SlottedEGraph where
  leader_valid := by simp [num_classes_empty]
  leader_self := by simp [num_classes_empty]
  leader_decreasing := by simp [num_classes_empty]
  group_perm := by simp [num_classes_empty]
  group_id := by simp [num_classes_empty]
  group_closed := by simp [num_classes_empty]
  hashcons_valid := by simp [empty_SlottedEGraph]
  hashcons_slots := by simp [empty_SlottedEGraph]

def sound_empty : SoundInv input empty_SlottedEGraph where
  rep := fun _ => Term.Var 0
  irrelevant := fun _ h => absurd h (by simp [num_classes_empty])
  leader := fun _ h => absurd h (by simp [num_classes_empty])
  group := fun _ h => absurd h (by simp [num_classes_empty])
  hashcons := fun _ _ h => absurd h (by simp [empty_SlottedEGraph])

/-! ## Unioning -/

def sound_union_rebuild {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x y: AppliedId}
    (hx: Valid eg x) (hy: Valid eg y) (p: Proof input (I.inst x) (I.inst y)) :
    SoundInv input (union_rebuild eg x y) ×' WF (union_rebuild eg x y) :=
  let R := sound_union_rebuild' I hwf hx hy p
  ⟨R.I', R.wf⟩

end Slotted
