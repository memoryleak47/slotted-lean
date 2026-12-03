module

public import SlottedLean.Soundness.Main

@[expose] public section

/-! Definitions for the completeness proof.

* `EQ eg x y`: `x` and `y` are valid and equal in `eg`.
* `HC eg N a`: the e-node `N` is (up to `EQ` on its children) an instance of a hashcons entry,
  and `a` is (up to `EQ`) the corresponding instance of the entry's e-class.
* `Rep eg t a`: the term `t` is represented by `a`, i.e. all its e-nodes are `HC`.
  Unlike "`add_term` doesn't change the e-graph", this is robust under unions and rebuilding.
* `Closed eg`: the hashcons is canonical and knows all symmetries of its e-nodes.
  In a closed e-graph, `HC` is functional, so `Rep` determines the result of `add_term`.
-/

namespace Slotted

-- `x` and `y` are valid and equal in `eg`.
def EQ (eg: SlottedEGraph) (x y: AppliedId) : Prop := Valid eg x ∧ Valid eg y ∧ is_eq eg x y = true

-- Two e-nodes are equal, if their heads agree and their children are `EQ`.
def NodeEQ (eg: SlottedEGraph) : Node → Node → Prop
  | .Var a, .Var b => a = b
  | .Bind v x, .Bind w y => v = w ∧ EQ eg x y
  | .App f xs, .App g ys => f = g ∧ List.Forall₂ (EQ eg) xs ys
  | _, _ => False

-- `N` is an instance of the hashcons entry `n ↦ e`, renaming dense slot `i` to `s[i]`, and `a` is the e-class of `N`.
def HC (eg: SlottedEGraph) (N: Node) (a: AppliedId) : Prop :=
  ∃ (n: Node) (e: AppliedId) (s: List Slot), eg.hashcons[n]? = some e ∧ s.Nodup ∧
    (∀ i ∈ n.slots, i < s.length) ∧ (∀ i < s.length, i ∈ n.slots) ∧
    NodeEQ eg N (n.map_slots (s.getD · 0)) ∧ EQ eg a (rename_dense s e)

-- `HC`, where the instance only uses slots of `N`. This makes it stable under renaming `N`.
def HCs (eg: SlottedEGraph) (N: Node) (a: AppliedId) : Prop :=
  ∃ (n: Node) (e: AppliedId) (s: List Slot), eg.hashcons[n]? = some e ∧ s.Nodup ∧
    (∀ i ∈ n.slots, i < s.length) ∧ (∀ i < s.length, i ∈ n.slots) ∧ (∀ x ∈ s, x ∈ N.slots) ∧
    NodeEQ eg N (n.map_slots (s.getD · 0)) ∧ EQ eg a (rename_dense s e)

mutual
-- `t` is represented by `a` in `eg`.
def Rep (eg: SlottedEGraph) : Term → AppliedId → Prop
  | .Var v, a => HCs eg (.Var v) a
  | .Bind v t, a => ∃ c, Rep eg t c ∧ HCs eg (.Bind v c) a
  | .App f ts, a => ∃ cs, RepList eg ts cs ∧ HCs eg (.App f cs) a

def RepList (eg: SlottedEGraph) : List Term → List AppliedId → Prop
  | [], [] => True
  | t :: ts, c :: cs => Rep eg t c ∧ RepList eg ts cs
  | _, _ => False
end

-- The hashcons is canonical and knows all symmetries of its e-nodes.
structure Closed (eg: SlottedEGraph) : Prop where
  wf : WF eg
  -- every key is the strong shape of its canonical form.
  key : ∀ (n: Node) (e: AppliedId), eg.hashcons[n]? = some e → (strong_shape_all eg.uf (canon_node eg n)).1 = n
  -- e-classes don't use the bound slot of their e-nodes.
  bound : ∀ (n: Node) (e: AppliedId), eg.hashcons[n]? = some e → ∀ s ∈ e.args, s ∉ n.bound_slots
  -- every variant of a key achieving its strong shape yields a symmetry of its e-class.
  sym : ∀ (n: Node) (e: AppliedId), eg.hashcons[n]? = some e → ∀ s ∈ (strong_shape_all eg.uf n).2, ∀ s' ∈ (strong_shape_all eg.uf n).2,
    EQ eg (rename_dense s e) (rename_dense s' e)

-- `eg'` knows at least the equalities and hashcons entries of `eg`.
structure Grows (eg eg': SlottedEGraph) : Prop where
  eq : ∀ x y, EQ eg x y → EQ eg' x y
  hc : ∀ N a, HCs eg N a → HCs eg' N a

end Slotted
