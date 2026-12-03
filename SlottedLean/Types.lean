module

public import Mathlib

@[expose] public section

namespace Slotted

abbrev Slot := ℕ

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


-- do we want partial bijections instead? in the impl we will for sure.
abbrev Renaming := Slot ≃ Slot
abbrev Equation := Term × Term
abbrev Input := List Equation

-- The set of *all* slots in a term
def slots (t: Term) : Set Slot := match t with
  | Term.Var v => {v}
  | Term.Bind v t' => {v} ∪ slots t'
  | Term.App _ args => ⋃ x ∈ args, slots x

def rename (m: Renaming) (t: Term): Term :=
  match t with
  | Term.Var v => Term.Var (m v)
  | Term.Bind v t' => Term.Bind (m v) (rename m t')
  | Term.App f args => Term.App f (args.map (rename m ·))

def flip (s₁ s₂: Slot) : Renaming where
  toFun := fun s => if s = s₁ then s₂ else if s = s₂ then s₁ else s
  invFun := fun s => if s = s₁ then s₂ else if s = s₂ then s₁ else s
  left_inv := by grind
  right_inv := by grind

mutual
inductive Proof (input: Input) : Term -> Term -> Type where
| Axiom x y : (x, y) ∈ input -> Proof input x y

| Refl e : Proof input e e
| Sym x y : Proof input x y -> Proof input y x
| Trans x y z : Proof input x y -> Proof input y z -> Proof input x z

| CongApp (f: String) : ProofList input l r -> Proof input (Term.App f l) (Term.App f r)
| CongBind v x y : Proof input x y -> Proof input (Term.Bind v x) (Term.Bind v y)

| Rename x y m : Proof input x y -> Proof input (rename m x) (rename m y)
| AlphaEquiv v v' b : v' ∉ slots b -> Proof input (Term.Bind v b) (Term.Bind v' (rename (flip v v') b))

inductive ProofList (input : Input) : List Term → List Term → Type where
  | nil : ProofList input [] []
  | cons {x y : Term} {xs ys : List Term} :
      Proof input x y → ProofList input xs ys → ProofList input (x :: xs) (y :: ys)
end


end Slotted
