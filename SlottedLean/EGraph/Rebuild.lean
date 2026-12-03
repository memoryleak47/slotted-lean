module

public import SlottedLean.EGraph.Shape

@[expose] public section

/-! Unioning e-classes, and restoring the congruence invariant via rebuilding. -/

namespace Slotted

-- Returns whether the e-graph was changed.
def union (eg: SlottedEGraph) (x y: AppliedId) : SlottedEGraph × Bool :=
  let (uf, changed) := eg.uf.union x y
  ({ eg with uf }, changed)

def is_eq (eg: SlottedEGraph) (x y: AppliedId) : Bool :=
  eg.uf.is_eq x y

-- Re-canonicalizes every hashcons entry w.r.t. the current union-find.
-- Entries whose e-nodes became equal collide; their applied-ids are returned as future unions.
-- `acc` collects the future unions of previous passes.
-- Terminates as each pass that doesn't reach a fixed point shrinks some e-class, i.e. removes at least one slot.
def rebuild_hashcons (eg: SlottedEGraph) (acc: List (AppliedId × AppliedId) := []) : SlottedEGraph × List (AppliedId × AppliedId) :=
  let (uf, hashcons, future_unions, shrunk) := eg.hashcons.fold (fun (uf, hashcons, future_unions, shrunk) n x =>
    -- `n` and `x` use the dense slots of `n`.
    let (shape, all_slots) := strong_shape_all uf (canon_node { eg with uf } n)
    let slots := all_slots.headD []
    -- canonicalizing the children of `n` might have removed some of its slots.
    -- Then these slots are redundant in `x` as well, so we shrink `x` accordingly.
    let (uf, x, shrunk) := match uf.shrink x (slots.filter (· ∉ n.bound_slots)) with
      | some (uf, x) => (uf, x, true)
      | none => (uf, uf.find x, shrunk)
    -- translate `x` into the dense slots of `shape`.
    let x : AppliedId := ⟨x.id, x.args.map (slots.idxOf ·)⟩
    -- every variant achieving `shape` with other slots yields a symmetry of `x`.
    let future_unions := all_slots.map (fun slots' => (rename_dense slots x, rename_dense slots' x)) ++ future_unions
    match hashcons[shape]? with
    | some y => (uf, hashcons, (x, y) :: future_unions, shrunk)
    | none => (uf, hashcons.insert shape x, future_unions, shrunk)
  ) (eg.uf, (∅ : Std.HashMap Node AppliedId), [], false)
  let eg := { uf, hashcons }
  -- shrinking changes the union-find, so other e-nodes might need to be re-canonicalized again.
  let acc := acc ++ future_unions
  if shrunk then rebuild_hashcons eg acc
  else (eg, acc)
partial_fixpoint

-- Unions all pairs in `unions`.
-- Returns whether any of these unions changed the e-graph (the dirty bit).
def union_all (eg: SlottedEGraph) (unions: List (AppliedId × AppliedId)) : SlottedEGraph × Bool :=
  unions.foldl (fun (eg, dirty) (x, y) =>
    let (eg, changed) := union eg x y
    (eg, dirty || changed)) (eg, false)

-- First performs all `future_unions`. If any of them changed the e-graph,
-- the hashcons is rebuilt, which might yield further unions, and we iterate.
-- Terminates as each e-graph changing union strictly decreases the lexicographic measure
-- (number of leaders, total arity of all leaders, total number of missing symmetries `Σ (arity! - |group|)`):
-- merging removes a leader, shrinking replaces a leader by one of smaller arity, and a new symmetry grows a group.
def rebuild (eg: SlottedEGraph) (future_unions: List (AppliedId × AppliedId)) : SlottedEGraph :=
  let (eg, dirty) := union_all eg future_unions
  if dirty then
    let (eg, future_unions) := rebuild_hashcons eg
    rebuild eg future_unions
  else eg
partial_fixpoint

-- Unions `x` and `y`, and restores the congruence invariant.
def union_rebuild (eg: SlottedEGraph) (x y: AppliedId) : SlottedEGraph :=
  rebuild eg [(x, y)]

end Slotted
