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

def is_eq : SlottedEGraph -> AppliedId -> AppliedId -> Bool := sorry

def add_term : SlottedEGraph -> Term -> SlottedEGraph × AppliedId := sorry

def union (eg: SlottedEGraph) (x y: AppliedId) : SlottedEGraph := sorry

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
