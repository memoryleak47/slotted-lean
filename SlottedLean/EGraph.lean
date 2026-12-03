import SlottedLean.Unionfind
import Std.Data.HashMap

namespace Slotted

inductive Node where
  | Var : Slot -> Node
  | Bind : Slot -> AppliedId -> Node
  | App : String -> List AppliedId -> Node
deriving BEq, Hashable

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
  (⟨x.id, args, sorry⟩, seen)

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

-- The slots bound by `n`, which are not visible from the outside.
def Node.bound_slots : Node → List Slot
  | Node.Bind v _ => [v]
  | _ => []

def add_node (eg: SlottedEGraph) (n: Node) : SlottedEGraph × AppliedId :=
  let (shape, slots) := weak_shape (canon_node eg n)
  -- translates `x` from the dense slots of `shape` back to the slots of `n`.
  let rename (x: AppliedId) : AppliedId := ⟨x.id, x.args.map (slots.getD · 0), sorry⟩

  match eg.hashcons[shape]? with
  | some x => (eg, rename x)
  | none =>
    -- the dense slots of `shape` which are not bound by it.
    let free := (List.range slots.length).filter (· ∉ shape.bound_slots)
    let (uf, k) := eg.uf.allocate_class free.length (PermGroup_trivial free.length)
    let x : AppliedId := ⟨k, free, List.nodup_range.filter _⟩
    ({ uf, hashcons := eg.hashcons.insert shape x }, rename x)

-- Returns whether the e-graph was changed.
def union (eg: SlottedEGraph) (x y: AppliedId) : SlottedEGraph × Bool :=
  let (uf, changed) := eg.uf.union x y
  ({ eg with uf }, changed)

def is_eq (eg: SlottedEGraph) (x y: AppliedId) : Bool :=
  eg.uf.is_eq x y

mutual
def add_term (eg: SlottedEGraph) (t: Term) : SlottedEGraph × AppliedId :=
  let (eg,n) := match t with
  | Term.Var v => (eg, Node.Var v)
  | Term.Bind v t' => let (eg, x') := add_term eg t'
                      (eg, Node.Bind v x')
  | Term.App f cs => let (eg, cs) := add_terms eg cs
                     (eg, Node.App f cs)
  add_node eg n
def add_terms (eg: SlottedEGraph) (l: List Term) : SlottedEGraph × List AppliedId :=
  match l with
  | [] => (eg, [])
  | x::xs => let (eg,xs) := add_terms eg xs
             let (eg,x) := add_term eg x
             (eg,x::xs)
end

def union_term (eg: SlottedEGraph) (x y: Term) : SlottedEGraph :=
  let (eg, x) := add_term eg x
  let (eg, y) := add_term eg y
  (union eg x y).1

def term_is_eq (eg: SlottedEGraph) (x y: Term) : Bool :=
  let (eg, x) := add_term eg x
  let (eg, y) := add_term eg y
  is_eq eg x y

def equate_all (input: Input) : SlottedEGraph :=
  match input with
  | [] => empty_SlottedEGraph
  | (x,y)::rest =>
      let eg := equate_all rest
      let eg := union_term eg x y
      eg

end Slotted
