module

public import Std.Data.HashSet

public import SlottedLean.Types

@[expose] public section

namespace Slotted

-- A permutation of `0, ..., n-1`, mapping `i` to `p[i]`.
abbrev Perm := List ℕ

def Perm_identity (arity: ℕ) : Perm := List.range arity

-- `(compose a b)[i] = a[b[i]]`, i.e. first apply `b`, then `a`.
def compose (a b: Perm) : Perm := b.map (a.getD · 0)

-- `(inverse p)[p[i]] = i`.
def inverse (p: Perm) : Perm := (List.range p.length).map (p.idxOf ·)

-- Expected to contain the identity, and to be closed under `compose` and `inverse`.
structure PermGroup where
  perms: Std.HashSet Perm
deriving Inhabited

-- The group only containing the identity.
def PermGroup_trivial (arity: ℕ) : PermGroup :=
  ⟨(∅ : Std.HashSet Perm).insert (Perm_identity arity)⟩

-- The orbit of position `i` under the group `g`.
-- As `g` is closed under composition, applying each element once is enough.
def orbit (g: PermGroup) (i: ℕ) : List ℕ :=
  (g.perms.toList.map (·.getD i 0)).dedup

-- Restricts `p` to the positions in `kept`, i.e. all other positions are dropped.
-- Position `kept[j]` becomes the new position `j`, so the indices shift.
-- Assumes `kept` to be closed under `p`.
def restrict_perm (kept: List ℕ) (p: Perm) : Perm :=
  kept.map (fun k => kept.idxOf (p.getD k 0))

-- Restricts every permutation of `g` to the positions in `kept`.
-- Assumes `kept` to be closed under `g`.
def restrict_group (g: PermGroup) (kept: List ℕ) : PermGroup :=
  ⟨Std.HashSet.ofList (g.perms.toList.map (restrict_perm kept))⟩

-- Adds all pairwise compositions of elements of `s` to `s`.
def compose_all (s: Std.HashSet Perm) : Std.HashSet Perm :=
  s.fold (fun acc a => s.fold (fun acc b => acc.insert (compose a b)) acc) s

-- Closes `s` under composition, by calling `compose_all` until a fixed point is reached.
-- For finite permutation groups, this also yields closure under inverses.
-- Terminates as `s` grows in each step, and there are at most `arity!` permutations.
def compose_closure (s: Std.HashSet Perm) : Std.HashSet Perm :=
  let s' := compose_all s
  if s'.size ≤ s.size then s else compose_closure s'
partial_fixpoint

-- Adds the generator `p` to `g`, and closes it again.
def add_generator (g: PermGroup) (p: Perm) : PermGroup :=
  ⟨compose_closure (g.perms.insert p)⟩

end Slotted
