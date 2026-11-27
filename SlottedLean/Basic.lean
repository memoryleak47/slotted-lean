import Mathlib
import Std.Data.HashMap

namespace Slotted

abbrev Slot := String
abbrev Id := ℕ
abbrev AppliedId := Id × List Slot
abbrev Node := String × List AppliedId

-- do we want to support binders in terms? or later?
inductive Term where
  | Var : Slot -> Term
  | App : String -> List Term -> Term

def Renaming := Slot -> Slot
abbrev Equation := Term × Term

def rename (m: Renaming) (t: Term) : Term :=
  match t with
  | Term.Var v => Term.Var (m v)
  | Term.App f args => Term.App f (args.map (rename m ·))

inductive Proof (input: Set Equation) : Term -> Term -> Type where
| Source x y : (x, y) ∈ input -> Proof input x y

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

end Slotted
