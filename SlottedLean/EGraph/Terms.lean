module

public import SlottedLean.EGraph.Rebuild

@[expose] public section

/-! Adding e-nodes and terms, and the term-level interface. -/

namespace Slotted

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
    let free_id : AppliedId := ⟨0, free⟩
    let group := all_slots.foldl (fun group slots' =>
      match perm_between arity (rename_dense slots free_id) (rename_dense slots' free_id) with
      | some p => add_generator group p
      | none => group) (PermGroup_trivial arity)
    let (uf, k) := eg.uf.allocate_class arity group
    let x : AppliedId := ⟨k, free⟩
    ({ uf, hashcons := eg.hashcons.insert shape x }, rename_dense slots x)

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
  | x::xs => let (eg,x) := add_term eg x
             let (eg,xs) := add_terms eg xs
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

-- Adds the equations of `input` from first to last.
def equate_all (input: Input) : SlottedEGraph :=
  input.foldl (fun eg (x, y) => union_term eg x y) empty_SlottedEGraph

end Slotted
