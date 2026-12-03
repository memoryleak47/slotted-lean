import Mathlib.GroupTheory.Perm.Basic
import Std.Data.HashSet

import SlottedLean.Types

namespace Slotted

instance [Hashable α] : Hashable (Vector α n) where
  hash v := hash v.toArray

structure Perm (arity: ℕ) where
  v: Vector (Fin arity) arity
  H_inj : Function.Injective v.get
deriving Hashable, DecidableEq

def Perm_identity (arity: ℕ): Perm arity where
  v := Vector.finRange arity
  H_inj := by intro i j h; simpa [Vector.get] using h

-- `(compose a b)[i] = a[b[i]]`, i.e. first apply `b`, then `a`.
def compose (a b: Perm arity) : Perm arity where
  v := Vector.ofFn fun i => a.v[b.v[i]]
  H_inj := by
    intro i j h
    simp at h
    exact b.H_inj (a.H_inj h)

def inverse (x: Perm arity) : Perm arity :=
  -- an injective function `Fin arity → Fin arity` is bijective, so we can invert it.
  have H_bij := Finite.injective_iff_bijective.mp x.H_inj
  { v := Vector.ofFn (Fintype.bijInv H_bij),
    H_inj := by
      intro i j h
      simp at h
      exact (Fintype.rightInverse_bijInv H_bij).injective h }

structure PermGroup (arity: ℕ): Type where
  perms: Std.HashSet (Perm arity)
  H_identity: Perm_identity arity ∈ perms
  H_compose_closed: ∀ x ∈ perms, ∀ y ∈ perms, compose x y ∈ perms
  H_inverse_closed: ∀ x ∈ perms, inverse x ∈ perms

theorem Perm_identity_getElem (i: ℕ) (hi: i < arity) : (Perm_identity arity).v[i] = ⟨i, hi⟩ := by
  simp [Perm_identity]

theorem Perm.ext' {a b : Perm arity} (h : a.v = b.v) : a = b := by
  cases a; cases b; cases h; rfl

theorem compose_identity : compose (Perm_identity arity) (Perm_identity arity) = Perm_identity arity := by
  apply Perm.ext'
  apply Vector.ext
  intro i hi
  simp [compose, Perm_identity_getElem]

theorem inverse_identity : inverse (Perm_identity arity) = Perm_identity arity := by
  have H_bij := Finite.injective_iff_bijective.mp (Perm_identity arity).H_inj
  apply Perm.ext'
  simp only [inverse]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have h := Fintype.rightInverse_bijInv H_bij ⟨i, hi⟩
  simp only [Vector.get, Fin.coe_cast, Vector.getElem_toArray] at h
  rw [Perm_identity_getElem] at h
  rw [Perm_identity_getElem]
  exact Fin.ext (congrArg Fin.val h)

-- The group only containing the identity.
def PermGroup_trivial (arity: ℕ) : PermGroup arity where
  perms := (∅ : Std.HashSet (Perm arity)).insert (Perm_identity arity)
  H_identity := by simp
  H_compose_closed := by
    intro x hx y hy
    simp at hx hy
    subst hx hy
    simp [compose_identity]
  H_inverse_closed := by
    intro x hx
    simp at hx
    subst hx
    simp [inverse_identity]

-- The orbit of position `i` under the group `g`.
-- As `g` is closed under composition, applying each element once is enough.
def orbit (g: PermGroup arity) (i: Fin arity) : List (Fin arity) :=
  (g.perms.toList.map (fun p => p.v[i])).dedup

-- Restricts `p` to the positions in `kept`, i.e. all other positions are dropped.
-- Position `kept[j]` becomes the new position `j`, so the indices shift.
-- Assumes `kept` to be closed under `p`.
def restrict_perm (kept: List (Fin arity)) (p: Perm arity) : Perm kept.length where
  v := Vector.ofFn fun j => ⟨kept.idxOf p.v[kept[j]], sorry⟩
  H_inj := sorry

-- Restricts every permutation of `g` to the positions in `kept`.
-- Assumes `kept` to be closed under `g`.
def restrict_group (g: PermGroup arity) (kept: List (Fin arity)) : PermGroup kept.length where
  perms := Std.HashSet.ofList (g.perms.toList.map (restrict_perm kept))
  H_identity := sorry
  H_compose_closed := sorry
  H_inverse_closed := sorry

-- Adds all pairwise compositions of elements of `s` to `s`.
def compose_all (s: Std.HashSet (Perm arity)) : Std.HashSet (Perm arity) :=
  s.fold (fun acc a => s.fold (fun acc b => acc.insert (compose a b)) acc) s

-- Closes `s` under composition, by calling `compose_all` until a fixed point is reached.
-- For finite permutation groups, this also yields closure under inverses.
def compose_closure (s: Std.HashSet (Perm arity)) : Std.HashSet (Perm arity) :=
  let s' := compose_all s
  if s'.size ≤ s.size then s else compose_closure s'
-- `s` grows in each step, but there are at most `arity!` permutations.
termination_by arity.factorial + 1 - s.size
decreasing_by sorry

-- Adds the generator `p` to `g`, and closes it again.
def add_generator (g: PermGroup arity) (p: Perm arity) : PermGroup arity where
  perms := compose_closure (g.perms.insert p)
  H_identity := sorry
  H_compose_closed := sorry
  H_inverse_closed := sorry

end Slotted
