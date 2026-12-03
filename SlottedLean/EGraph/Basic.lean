module

public import SlottedLean.Unionfind
public import Std.Data.HashMap

@[expose] public section

/-! E-nodes, the e-graph, and an order on e-nodes. -/

namespace Slotted

inductive Node where
  | Var : Slot -> Node
  | Bind : Slot -> AppliedId -> Node
  | App : String -> List AppliedId -> Node
deriving DecidableEq, Hashable

structure SlottedEGraph where
  uf: UnionFind
  hashcons: Std.HashMap Node AppliedId

def empty_SlottedEGraph : SlottedEGraph where
  uf := UnionFind.empty
  hashcons := ∅

-- Canonicalizes every child of `n` via `find`.
def canon_node (eg: SlottedEGraph) (n: Node) : Node :=
  match n with
  | Node.Var s => Node.Var s
  | Node.Bind v x => Node.Bind v (eg.uf.find x)
  | Node.App f xs => Node.App f (xs.map eg.uf.find)

-- The slots bound by `n`, which are not visible from the outside.
def Node.bound_slots : Node → List Slot
  | Node.Bind v _ => [v]
  | _ => []

-- Lexicographic comparison of lists.
def cmp_list (cmp: α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a::as, b::bs => (cmp a b).then (cmp_list cmp as bs)

def AppliedId.cmp (x y: AppliedId) : Ordering :=
  (compare x.id y.id).then (cmp_list compare x.args y.args)

-- A lexicographic order on nodes.
def Node.cmp : Node → Node → Ordering
  | Node.Var a, Node.Var b => compare a b
  | Node.Var _, _ => .lt
  | _, Node.Var _ => .gt
  | Node.Bind v x, Node.Bind w y => (compare v w).then (x.cmp y)
  | Node.Bind _ _, _ => .lt
  | _, Node.Bind _ _ => .gt
  | Node.App f xs, Node.App g ys => (compare f g).then (cmp_list AppliedId.cmp xs ys)

-- Translates `x` from dense slots to real slots, where dense slot `i` is `slots[i]`.
def rename_dense (slots: List Slot) (x: AppliedId) : AppliedId :=
  ⟨x.id, x.args.map (slots.getD · 0)⟩

end Slotted
