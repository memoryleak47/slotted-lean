import SlottedLean.Types
import SlottedLean.PermGroup

namespace Slotted

abbrev Id := ℕ

structure AppliedId where
  id: Id
  args: List Slot
deriving BEq, Hashable, Inhabited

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

-- Removes the slots of `x` not occuring in `keep` (and their orbits) from the e-class of `x`.
-- Returns `none` if there is nothing to shrink, otherwise the new union-find and the canonical `x`.
def shrink (uf: UnionFind) (x: AppliedId) (keep: List Slot) : Option (UnionFind × AppliedId) :=
  let x := find uf x
  let c := uf.classes[x.id]!

  -- the slots of `x` not occuring in `keep`.
  let redundants : List Slot := x.args.filter (· ∉ keep)
  -- nothing to shrink.
  if redundants.isEmpty then none else
  -- their positions within `x.args`.
  let redundants : List ℕ := redundants.map (x.args.idxOf ·)
  -- closed under the group of `c`.
  let redundants : List ℕ := (redundants.flatMap (orbit c.group)).dedup
  let kept : List ℕ := (List.range c.arity).filter (· ∉ redundants)
  let (uf, c') := allocate_class uf kept.length (restrict_group c.group kept)
  -- make `x.id` point to `c'`, passing along only the `kept` slots.
  let uf : UnionFind := ⟨uf.classes.set x.id { c with leader := ⟨c', kept⟩ }⟩
  some (uf, find uf x)

-- Removes the slots of `x` not occuring in `y` (and their orbits) from the e-class of `x`.
-- Returns `none` if there is nothing to shrink.
def shrink_directed (uf: UnionFind) (x y: AppliedId) : Option (UnionFind × AppliedId × AppliedId) :=
  let y := find uf y
  match shrink uf x y.args with
  | some (uf, x) => some (uf, x, find uf y)
  | none => none

-- Shrinks `x` and `y` until both use the same set of slots.
-- The results are canonical w.r.t. `find` in the returned union-find.
-- The returned `Bool` states whether anything was shrunk (or `shrunk` was already set),
-- i.e. whether the union-find was changed.
-- Terminates as each shrinking step removes at least one slot of `x` or `y`.
def shrink_union (uf: UnionFind) (x y: AppliedId) (shrunk: Bool := false) : UnionFind × AppliedId × AppliedId × Bool :=
  match shrink_directed uf x y with
  | some (uf, x, y) => shrink_union uf x y true
  | none =>
  match shrink_directed uf y x with
  | some (uf, y, x) => shrink_union uf x y true
  | none => (uf, find uf x, find uf y, shrunk)
partial_fixpoint

-- Unions `x` and `y`.
-- Returns whether the union-find was changed.
def union (uf: UnionFind) (x y: AppliedId) : UnionFind × Bool :=
  let (uf, x, y, shrunk) := shrink_union uf x y

  if x.id = y.id then
    -- symmetry: add `perm_between x y` as a generator to the group of `x.id`.
    let c := uf.classes[x.id]!
    match perm_between c.arity x y with
    | none => (uf, shrunk) -- should be dead code, as `x` and `y` use the same slots after shrinking.
    | some p =>
      -- the symmetry is already known.
      if c.group.perms.contains p then (uf, shrunk) else
      (⟨uf.classes.set x.id { c with group := add_generator c.group p }⟩, true)
  else
    -- UF move: the larger id `a` points to the smaller id `b`.
    let (a, b) := if x.id < y.id then (y, x) else (x, y)
    let c := uf.classes[a.id]!
    -- `a.id[a.args] = b.id[b.args]`, so the new leader of `a.id` is `b.id`,
    -- applied to the positions of `b.args` within `a.args`.
    let leader : AppliedId := ⟨b.id, b.args.map (a.args.idxOf ·)⟩
    let uf : UnionFind := ⟨uf.classes.set a.id { c with leader }⟩
    -- the symmetries of `a.id` carry over to `b.id`:
    -- each variant of `a` canonicalizes to a variant of `b`.
    let cb := uf.classes[b.id]!
    let group := (uf.applied_id_variants a).foldl (fun group a' =>
      match perm_between cb.arity b (find uf a') with
      | some p => if group.perms.contains p then group else add_generator group p
      | none => group) cb.group
    (⟨uf.classes.set b.id { cb with group }⟩, true)

def is_eq (uf: UnionFind) (x y: AppliedId): Bool :=
  let x := find uf x
  let y := find uf y
  if x.id ≠ y.id then false else
  let c := uf.classes[x.id]!
  match perm_between c.arity x y with
  | none => false
  | some p => c.group.perms.contains p

end UnionFind

end Slotted
