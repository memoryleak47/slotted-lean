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

-- Like `strong_shape`, but returns the slot lists of *all* variants achieving the minimal shape.
-- The first one is the one chosen by `strong_shape`.
-- Different slot lists for the same shape express symmetries of `n`.
def strong_shape_all (uf: UnionFind) (n: Node) : Node × List (List Slot) :=
  let shapes := weak_shape n :: (node_variants uf n).map weak_shape
  let best := shapes.foldl (fun best s => if s.1.cmp best == .lt then s.1 else best) (weak_shape n).1
  (best, (shapes.filter (·.1.cmp best == .eq)).map (·.2))

-- The weak shape of the minimal variant of `n` (w.r.t. `Node.cmp` on the shapes).
-- Thus, nodes that are equivalent via the permutation groups of their children get the same strong shape.
-- The children of `n` are expected to be canonical.
def strong_shape (uf: UnionFind) (n: Node) : Node × List Slot :=
  let (shape, all_slots) := strong_shape_all uf n
  (shape, all_slots.headD [])

-- Translates `x` from dense slots to real slots, where dense slot `i` is `slots[i]`.
def rename_dense (slots: List Slot) (x: AppliedId) : AppliedId :=
  ⟨x.id, x.args.map (slots.getD · 0), sorry⟩

def add_node (eg: SlottedEGraph) (n: Node) : SlottedEGraph × AppliedId :=
  let (shape, all_slots) := strong_shape_all eg.uf (canon_node eg n)
  let slots := all_slots.headD []

  match eg.hashcons[shape]? with
  | some x => (eg, rename_dense slots x)
  | none =>
    -- the dense slots of `shape` which are not bound by it.
    let free := (List.range slots.length).filter (· ∉ shape.bound_slots)
    let arity := free.length
    -- every variant achieving `shape` with other slots yields a symmetry of the new e-class.
    let free_id : AppliedId := ⟨0, free, List.nodup_range.filter _⟩
    let group := all_slots.foldl (fun group slots' =>
      match perm_between arity (rename_dense slots free_id) (rename_dense slots' free_id) with
      | some ⟨p, _⟩ => add_generator group p
      | none => group) (PermGroup_trivial arity)
    let (uf, k) := eg.uf.allocate_class arity group
    let x : AppliedId := ⟨k, free, List.nodup_range.filter _⟩
    ({ uf, hashcons := eg.hashcons.insert shape x }, rename_dense slots x)

-- Returns whether the e-graph was changed.
def union (eg: SlottedEGraph) (x y: AppliedId) : SlottedEGraph × Bool :=
  let (uf, changed) := eg.uf.union x y
  ({ eg with uf }, changed)

def is_eq (eg: SlottedEGraph) (x y: AppliedId) : Bool :=
  eg.uf.is_eq x y

-- Re-canonicalizes every hashcons entry w.r.t. the current union-find.
-- Entries whose e-nodes became equal collide; their applied-ids are returned as future unions.
def rebuild_hashcons (eg: SlottedEGraph) : SlottedEGraph × List (AppliedId × AppliedId) :=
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
    let x : AppliedId := ⟨x.id, x.args.map (slots.idxOf ·), sorry⟩
    -- every variant achieving `shape` with other slots yields a symmetry of `x`.
    let future_unions := all_slots.map (fun slots' => (rename_dense slots x, rename_dense slots' x)) ++ future_unions
    match hashcons[shape]? with
    | some y => (uf, hashcons, (x, y) :: future_unions, shrunk)
    | none => (uf, hashcons.insert shape x, future_unions, shrunk)
  ) (eg.uf, (∅ : Std.HashMap Node AppliedId), [], false)
  let eg := { uf, hashcons }
  -- shrinking changes the union-find, so other e-nodes might need to be re-canonicalized again.
  if shrunk then
    let (eg, more_unions) := rebuild_hashcons eg
    (eg, future_unions ++ more_unions)
  else (eg, future_unions)
-- TODO: real termination argument. Each shrinking removes a slot.
termination_by eg.hashcons.size
decreasing_by sorry

-- Pops equations from `future_unions` and unions them.
-- Whenever a union changes the e-graph, the hashcons is rebuilt, which might yield further unions.
def rebuild (eg: SlottedEGraph) (future_unions: List (AppliedId × AppliedId)) : SlottedEGraph :=
  match future_unions with
  | [] => eg
  | (x, y) :: rest =>
    let (eg, changed) := union eg x y
    if changed then
      let (eg, new_unions) := rebuild_hashcons eg
      rebuild eg (new_unions ++ rest)
    else rebuild eg rest
-- TODO: real termination argument.
termination_by future_unions.length
decreasing_by all_goals sorry

-- Unions `x` and `y`, and restores the congruence invariant.
def union_rebuild (eg: SlottedEGraph) (x y: AppliedId) : SlottedEGraph :=
  rebuild eg [(x, y)]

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
  union_rebuild eg x y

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
