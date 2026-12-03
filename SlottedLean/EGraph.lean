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

structure SlottedEGraph where
  --        arity  group       leader
  uf: List (ℕ ×    PermGroup × AppliedId)
  hashcons: Std.HashMap Node AppliedId

  H_uf_down: ∀ i (h: i < uf.length), uf[i].2.2.1 ≤ i

def empty_SlottedEGraph : SlottedEGraph where
  uf := []
  hashcons := ∅
  H_uf_down := by grind

def add_node (eg: SlottedEGraph) (n: Node) : SlottedEGraph × AppliedId := sorry
def union (eg: SlottedEGraph) (x y: AppliedId) : SlottedEGraph := sorry

-- TODO termination
def find (eg: SlottedEGraph) (x: AppliedId) : AppliedId :=
  let (id,args) := x
  let trust_me_bro: id < eg.uf.length := sorry
  let id' := eg.uf[id].2.2.1
  let args' := eg.uf[id].2.2.2
  if id = id' then x
  else
    find eg (id',args')
termination_by x.1
decreasing_by
  let Hdown := eg.H_uf_down _ trust_me_bro
  grind


def is_eq (eg: SlottedEGraph) (x y: AppliedId): Bool :=
  let x := find eg x
  let y := find eg y
  x == y -- TODO: respect groups!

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
