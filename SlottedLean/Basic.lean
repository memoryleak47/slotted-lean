import Mathlib
import Std.Data.HashMap

namespace Slotted

abbrev Slot := String
abbrev Id := ℕ
abbrev AppliedId := Id × List Slot
abbrev Node := String × List AppliedId

inductive Term where
  | Var : Slot -> Term -- x
  | Bind : Slot -> Term -> Term -- \x. t
  | App : String -> List Term -> Term -- f(t_1, ..., t_n)

abbrev Renaming := Slot -> Slot
abbrev Equation := Term × Term
abbrev Input := Set Equation

def rename (m: Renaming) (t: Term) : Term :=
  match t with
  | Term.Var v => Term.Var (m v)
  | Term.Bind v t => sorry
  | Term.App f args => Term.App f (args.map (rename m ·))

inductive Proof (input: Input) : Term -> Term -> Type where
| Axiom x y : (x, y) ∈ input -> Proof input x y

| Refl e : Proof input e e
| Sym x y : Proof input x y -> Proof input y x
| Trans x y z : Proof input x y -> Proof input y z -> Proof input x z

-- | Cong (f: String) (args1: List Term) (args2: List Term) : args1.length = args2.length -> ∀ i, i < args1.length, Proof input x[i] y[i]
| Rename x y m : Proof input x y -> Proof input (rename m x) (rename m y)

abbrev PermGroup := List Renaming

--                     arity  group       leader
def Unionfind := List (ℕ ×    PermGroup × AppliedId)
def Hashcons := Std.HashMap Node AppliedId

def SlottedEGraph := Unionfind × Hashcons


def is_eq : SlottedEGraph -> AppliedId -> AppliedId -> Bool := sorry

def term_is_eq : SlottedEGraph -> Term -> Term -> Bool := sorry

def equate_all : Input -> SlottedEGraph := sorry

theorem SlottedEquivalence (input: Input) : ∀ x y, term_is_eq (equate_all input) x y <-> Nonempty (Proof input x y) := by sorry

end Slotted
