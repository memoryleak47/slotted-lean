module

public import SlottedLean.Soundness.Defs

@[expose] public section

/-! Soundness of `find`.

`find` is defined via `partial_fixpoint`, so we reason about it by well-founded induction
on the union-find measure `(arity, id)`, unfolding it via its equation lemma. -/

namespace Slotted

variable {input: Input} {eg: SlottedEGraph}

-- Picking distinct positions out of a list without duplicates gives a list without duplicates.
theorem nodup_map_getD {l xs: List ℕ} (hl: l.Nodup) (hlt: ∀ j ∈ l, j < xs.length) (hxs: xs.Nodup) :
    (l.map (xs.getD · 0)).Nodup := by
  apply hl.map_on
  intro a ha b hb hab
  simp only [List.getD_eq_getElem _ _ (hlt a ha), List.getD_eq_getElem _ _ (hlt b hb)] at hab
  exact (hxs.getElem_inj_iff).mp hab

-- One union-find step keeps applied-ids valid.
theorem valid_apply_uf_entry (hwf: WF eg) {x: AppliedId} (hx: Valid eg x) :
    Valid eg (apply_uf_entry x (eg.cls x.id).leader) := by
  obtain ⟨hid, hnodup, hlen, hlt⟩ := hwf.leader_valid x.id hx.1
  refine ⟨hid, nodup_map_getD hnodup (fun j hj => hx.2.2 ▸ hlt j hj) hx.2.1, ?_⟩
  simp [apply_uf_entry, hlen]

theorem find_self {x: AppliedId} (h: x.id = (eg.cls x.id).leader.id) : eg.uf.find x = x := by
  rw [UnionFind.find.eq_1]
  exact ite_eq_left h

theorem find_step {x: AppliedId} (h: ¬ x.id = (eg.cls x.id).leader.id) :
    eg.uf.find x = eg.uf.find (apply_uf_entry x (eg.cls x.id).leader) := by
  conv => lhs; rw [UnionFind.find.eq_1]
  exact ite_eq_right h

-- A union-find step decreases `(arity, id)` lexicographically.
theorem find_step_decreasing (hwf: WF eg) {x: AppliedId} (hx: Valid eg x) (h: ¬ x.id = (eg.cls x.id).leader.id) :
    Prod.Lex (· < ·) (· < ·)
      (eg.arity (eg.cls x.id).leader.id, (eg.cls x.id).leader.id) (eg.arity x.id, x.id) := by
  rcases hwf.leader_decreasing x.id hx.1 (Ne.symm h) with hlt | ⟨heq, hlt⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]; exact Prod.Lex.right _ hlt

theorem valid_find (hwf: WF eg) (x: AppliedId) (hx: Valid eg x) : Valid eg (eg.uf.find x) := by
  by_cases h : x.id = (eg.cls x.id).leader.id
  · rw [find_self h]; exact hx
  · rw [find_step h]
    exact valid_find hwf _ (valid_apply_uf_entry hwf hx)
termination_by (eg.arity x.id, x.id)
decreasing_by exact find_step_decreasing hwf hx h

-- `x` and `find x` represent provably equal terms.
def sound_find (I: SoundInv input eg) (hwf: WF eg) (x: AppliedId) (hx: Valid eg x) :
    Proof input (I.inst x) (I.inst (eg.uf.find x)) :=
  if h : x.id = (eg.cls x.id).leader.id then
    (find_self h).symm ▸ Proof.Refl _
  else
    let p := I.leader x.id hx.1 x.args hx.2.1 hx.2.2
    let q := sound_find I hwf _ (valid_apply_uf_entry hwf hx)
    (find_step h).symm ▸ Proof.Trans _ _ _ p q
termination_by (eg.arity x.id, x.id)
decreasing_by exact find_step_decreasing hwf hx h

end Slotted
