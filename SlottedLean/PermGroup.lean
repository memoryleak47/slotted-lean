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

end Slotted
