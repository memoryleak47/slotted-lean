module

public import SlottedLean.Soundness.Find

@[expose] public section

/-! Soundness of `is_eq`. -/

namespace Slotted

variable {input: Input} {eg: SlottedEGraph}

-- `perm_between x y` maps `i` to the position of `x.args[i]` within `y.args`,
-- so picking the args of `y` at these positions yields the args of `x` again.
theorem perm_between_map {arity: ℕ} {x y: AppliedId} {p: Perm} (h: perm_between arity x y = some p) :
    p.map (y.args.getD · 0) = x.args := by
  unfold perm_between at h
  split at h
  · rename_i hc
    obtain ⟨-, -, hall⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    rw [List.map_map]
    conv => rhs; rw [← List.map_id x.args]
    apply List.map_congr_left
    intro a ha
    have hmem : a ∈ y.args := by simpa using List.all_eq_true.mp hall a ha
    have hlt := List.idxOf_lt_length_iff.mpr hmem
    simp [List.getElem?_eq_getElem hlt, List.getElem_idxOf]
  · simp at h

-- Unfolds a successful `is_eq` check.
theorem is_eq_spec {x y: AppliedId} {p: Perm}
    (hp: perm_between (eg.arity (eg.uf.find x).id) (eg.uf.find x) (eg.uf.find y) = some p)
    (h: is_eq eg x y = true) :
    (eg.uf.find x).id = (eg.uf.find y).id ∧ p ∈ (eg.cls (eg.uf.find x).id).group.perms := by
  simp only [is_eq, UnionFind.is_eq] at h
  split at h
  · simp at h
  · rename_i hid
    simp only [ne_eq, Decidable.not_not] at hid
    refine ⟨hid, ?_⟩
    simp only [SlottedEGraph.arity, SlottedEGraph.cls] at hp
    rw [hp] at h
    exact Std.HashSet.mem_iff_contains.mpr h

theorem is_eq_perm {x y: AppliedId} (h: is_eq eg x y = true) :
    (perm_between (eg.arity (eg.uf.find x).id) (eg.uf.find x) (eg.uf.find y)).isSome := by
  simp only [is_eq, UnionFind.is_eq] at h
  split at h
  · simp at h
  · simp only [SlottedEGraph.arity, SlottedEGraph.cls]
    split at h <;> simp_all

def sound_is_eq (I: SoundInv input eg) (hwf: WF eg) {x y: AppliedId}
    (hx: Valid eg x) (hy: Valid eg y) (h: is_eq eg x y = true) : Proof input (I.inst x) (I.inst y) :=
  let x' := eg.uf.find x
  let y' := eg.uf.find y
  have hx' : Valid eg x' := valid_find hwf x hx
  have hy' : Valid eg y' := valid_find hwf y hy
  match hp : perm_between (eg.arity x'.id) x' y' with
  | none => absurd (is_eq_perm h) (by simp [x', y', hp])
  | some p =>
    have hid := (is_eq_spec hp h).1
    have hmem : p ∈ (eg.cls y'.id).group.perms := hid ▸ (is_eq_spec hp h).2
    -- `y' ~ x'` via the symmetry `p` of their e-class.
    let q : Proof input (I.inst y') (Slotted.inst (I.rep y'.id) x'.args) :=
      perm_between_map hp ▸ I.group y'.id hy'.1 p hmem y'.args hy'.2.1 hy'.2.2
    let q : Proof input (I.inst y') (I.inst x') := by
      simp only [SoundInv.inst] at q ⊢; rw [hid]; exact q
    -- `x ~ x' ~ y' ~ y`
    Proof.Trans _ _ _ (sound_find I hwf x hx)
      (Proof.Trans _ _ _ (Proof.Sym _ _ q) (Proof.Sym _ _ (sound_find I hwf y hy)))

end Slotted
