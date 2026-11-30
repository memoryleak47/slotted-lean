import SlottedLean.Types
import Std.Data.HashMap

namespace Slotted

abbrev AppliedId := Id × List Slot

inductive Node where
  | Var : Slot -> Node
  | Bind : Slot -> AppliedId -> Node
  | App : String -> List AppliedId -> Node
deriving BEq, Hashable

abbrev PermGroup := List Renaming

--                     arity  group       leader
abbrev Unionfind := List (ℕ ×    PermGroup × AppliedId)
abbrev Hashcons := Std.HashMap Node AppliedId

def SlottedEGraph := Unionfind × Hashcons

def empty_SlottedEGraph : SlottedEGraph := ([], ∅)

def add_node (eg: SlottedEGraph) (n: Node) : SlottedEGraph × AppliedId := sorry
def union (eg: SlottedEGraph) (x y: AppliedId) : SlottedEGraph := sorry
def is_eq : SlottedEGraph -> AppliedId -> AppliedId -> Bool := sorry


def op_through {S T U} (l: List T) (op: S -> T -> S×U) (s: S) : S × List U :=
  match l with
  | [] => (s, [])
  | x::xs => let (s,xs) := op_through xs op s
             let (s,x) := op s x
             (s,x::xs)

def add_term (eg: SlottedEGraph) (t: Term) : SlottedEGraph × AppliedId :=
  match t with
  | Term.Var v => add_node eg (Node.Var v)
  | Term.Bind v t' => let (eg, x') := add_term eg t'
                      add_node eg (Node.Bind v x')
  | Term.App f cs => let (eg,cs) := op_through cs add_term eg
                     add_node eg (Node.App f cs)

def union_term (eg: SlottedEGraph) (x y: Term) : SlottedEGraph :=
  let (eg, x) := add_term eg x
  let (eg, y) := add_term eg y
  union eg x y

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
