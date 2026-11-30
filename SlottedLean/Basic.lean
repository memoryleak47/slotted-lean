import Mathlib
import Std.Data.HashMap

namespace Slotted

abbrev Slot := String

-- "Bind" is for binding variables.
-- Importantly, e-nodes that want to bind multiple variables in one go, or have multiple term children can't be directly expressed with this.
-- For example `let x=t in b` wants to be `Let(x, t, b)` which is not possible using this.
-- Thus, you have to decompose it into `LetOuter(Bind(x, b), t)`.
-- I prefer this, as it keeps the semantics much simpler.
-- Note that `Bind` is not necessarily a lambda, it does not automatically have beta-reduction.
-- Its only pre-defined property is alpha-equivalence.
inductive Term where
  | Var : Slot -> Term -- x
  | Bind : Slot -> Term -> Term -- \x. t
  | App : String -> List Term -> Term -- f(t_1, ..., t_n)

abbrev Id := ℕ
abbrev AppliedId := Id × List Slot
inductive Node where
  | Var : Slot -> Node
  | Bind : Slot -> AppliedId -> Node
  | App : String -> List AppliedId -> Node
deriving BEq, Hashable

abbrev Renaming := Slot -> Slot
abbrev Equation := Term × Term
abbrev Input := List Equation

def rename (m: Renaming) (t: Term) : Term :=
  match t with
  | Term.Var v => Term.Var (m v)
  | Term.Bind v t => sorry
  | Term.App f args => Term.App f (args.map (rename m ·))

def slots (t: Term) : Set Slot := sorry

inductive Proof (input: Input) : Term -> Term -> Type where
| Axiom x y : (x, y) ∈ input -> Proof input x y

| Refl e : Proof input e e
| Sym x y : Proof input x y -> Proof input y x
| Trans x y z : Proof input x y -> Proof input y z -> Proof input x z

-- | CongApp (f: String) (args1: List Term) (args2: List Term) : args1.length = args2.length -> ∀ i, i < args1.length, Proof input x[i] y[i]
| CongBind v x y : Proof input x y -> Proof input (Term.Bind v x) (Term.Bind v y)

-- TODO m should rename v to v' and leave the rest unchanged
| AlphaEquiv v v' b m : v' ∉ (slots b) -> Proof input (Term.Bind v b) (Term.Bind v' (rename m b))

| Rename x y m : Proof input x y -> Proof input (rename m x) (rename m y)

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

def SlottedSoundness (input: Input) (x y: Term) (H: term_is_eq (equate_all input) x y) : Proof input x y := by sorry
def SlottedCompleteness (input: Input) (x y: Term) (p: Proof input x y): term_is_eq (equate_all input) x y := by sorry

theorem SlottedEquivalence (input: Input) : ∀ x y, term_is_eq (equate_all input) x y <-> Nonempty (Proof input x y) := by
  intros x y
  constructor
  · intros A
    apply Nonempty.intro (SlottedSoundness input x y A)
  · intros A
    obtain ⟨a⟩ := A
    apply (SlottedCompleteness input x y a)

end Slotted
