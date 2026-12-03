module

public import SlottedLean.Unionfind.Basic

@[expose] public section

/-! Removing redundant slots from e-classes. -/

namespace Slotted

namespace UnionFind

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

end UnionFind

end Slotted
