module

public import SlottedLean.Types
public import SlottedLean.PermGroup

@[expose] public section

/-! Union-find data structure, and following its chains via `find`. -/

namespace Slotted

abbrev Id := ℕ

structure AppliedId where
  id: Id
  args: List Slot
deriving DecidableEq, Hashable, Inhabited

structure Class where
  arity: ℕ
  group: PermGroup
  leader: AppliedId
deriving Inhabited

-- Expected invariant: each union-find step either strictly decreases the number of slots,
-- or keeps it and points to a smaller-or-equal id (equal means `i` is its own leader).
structure UnionFind where
  classes: List Class
deriving Inhabited

-- Canonizes `x` using the union-find entry `x.id ↦ leader`.
-- The slots in `leader.args` are indices into `x.args`.
def apply_uf_entry (x leader: AppliedId) : AppliedId :=
  ⟨leader.id, leader.args.map (x.args.getD · 0)⟩

-- for an input like `perm_between 3 id3[x, y, z] id3[y, x, z]`
-- it should return `Some [0 -> 1, 1 -> 0, 2 -> 2]`.
-- i.e. it maps `i` to the position of `x.args[i]` within `y.args`.
-- Returns `none` if `x` or `y` don't have `arity` many args, or `y.args` is not a rearrangement of `x.args`.
def perm_between (arity: ℕ) (x y : AppliedId) : Option Perm :=
  if x.args.length = arity ∧ y.args.length = arity ∧ x.args.all (y.args.contains ·) then
    some (x.args.map (y.args.idxOf ·))
  else none

namespace UnionFind

def empty : UnionFind := ⟨[]⟩

-- All versions of `x` that are equivalent to it via the permutation group of its e-class.
-- `x` is expected to be canonical.
def applied_id_variants (uf: UnionFind) (x: AppliedId) : List AppliedId :=
  uf.classes[x.id]!.group.perms.toList.map fun p => ⟨x.id, p.map (x.args.getD · 0)⟩

-- Follows the union-find chain of `x` to its leader.
-- Terminates as each union-find step decreases `(number of slots, id)` lexicographically,
-- so a chain visits every e-class at most once.
def find (uf: UnionFind) (x: AppliedId) : AppliedId :=
  let y := uf.classes[x.id]!.leader
  if x.id = y.id then x
  else find uf (apply_uf_entry x y)
partial_fixpoint

-- Allocates a new e-class with the given arity and group, which is its own leader.
def allocate_class (uf: UnionFind) (arity: ℕ) (group: PermGroup) : UnionFind × Id :=
  let k := uf.classes.length
  (⟨uf.classes ++ [{ arity, group, leader := ⟨k, List.range arity⟩ }]⟩, k)

end UnionFind

end Slotted
