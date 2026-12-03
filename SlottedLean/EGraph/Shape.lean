module

public import SlottedLean.EGraph.Basic

@[expose] public section

/-! Weak and strong shapes of e-nodes. -/

namespace Slotted

-- Renames `s` to its dense name, i.e. its position in `seen`.
-- Unseen slots get the next free dense name.
def weak_shape_slot (s: Slot) (seen: List Slot) : Slot × List Slot :=
  match seen.idxOf? s with
  | some i => (i, seen)
  | none => (seen.length, seen ++ [s])

def weak_shape_applied_id (x: AppliedId) (seen: List Slot) : AppliedId × List Slot :=
  let (args, seen) := x.args.foldl (fun (args, seen) s =>
    let (s, seen) := weak_shape_slot s seen
    (args ++ [s], seen)) ([], seen)
  (⟨x.id, args⟩, seen)

-- Renames the slots of `n` to `0, 1, 2, ...` in the order they are first seen (left-to-right).
-- The returned list maps the dense slots back to the original slots, i.e. dense slot `i` was `slots[i]`.
def weak_shape (n: Node) : Node × List Slot :=
  match n with
  | Node.Var s => (Node.Var 0, [s])
  | Node.Bind v x =>
    let (x, seen) := weak_shape_applied_id x [v]
    (Node.Bind 0 x, seen)
  | Node.App f xs =>
    let (xs, seen) := xs.foldl (fun (xs, seen) x =>
      let (x, seen) := weak_shape_applied_id x seen
      (xs ++ [x], seen)) ([], [])
    (Node.App f xs, seen)

-- All versions of `n` that are equivalent to it via the permutation groups of its children.
-- The children of `n` are expected to be canonical.
def node_variants (uf: UnionFind) (n: Node) : List Node :=
  match n with
  | Node.Var s => [Node.Var s]
  | Node.Bind v x => (uf.applied_id_variants x).map (Node.Bind v ·)
  | Node.App f xs =>
    -- the cartesian product of the variants of all children.
    let variants := xs.foldr (fun x acc =>
      (uf.applied_id_variants x).flatMap (fun x' => acc.map (x' :: ·))) [[]]
    variants.map (Node.App f ·)

-- The strong shape of `n`: the weak shape of the minimal variant of `n` (w.r.t. `Node.cmp` on the shapes).
-- Thus, nodes that are equivalent via the permutation groups of their children get the same strong shape.
-- Also returns the slot lists of *all* variants achieving the minimal shape;
-- different slot lists for the same shape express symmetries of `n`.
-- The children of `n` are expected to be canonical.
-- `n` itself is among its variants, as every group contains the identity.
def strong_shape_all (uf: UnionFind) (n: Node) : Node × List (List Slot) :=
  let shapes := (node_variants uf n).map weak_shape
  let best := shapes.foldl (fun best s => if s.1.cmp best == .lt then s.1 else best) (weak_shape n).1
  (best, (shapes.filter (·.1.cmp best == .eq)).map (·.2))

end Slotted
