module

public import SlottedLean.Unionfind.Shrink

@[expose] public section

/-! Unioning applied-ids, and checking them for equality. -/

namespace Slotted

namespace UnionFind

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
