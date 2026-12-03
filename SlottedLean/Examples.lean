import SlottedLean.EGraph

namespace Slotted.Examples

-- some slot names
def x : Slot := 0
def y : Slot := 1
def z : Slot := 2
def w : Slot := 3

-- helpers for writing terms
def var (s: Slot) : Term := Term.Var s
def lam (s: Slot) (b: Term) : Term := Term.Bind s b
def app (f: String) (args: List Term) : Term := Term.App f args
def const (c: String) : Term := Term.App c []

-- `equal input a b` asks whether `a = b` follows from the equations in `input`.
def equal (input: Input) (a b: Term) : Bool :=
  term_is_eq (equate_all input) a b

/-! ## Basics -/

-- reflexivity
#guard equal [] (const "a") (const "a")

-- different constants are not equal
#guard !equal [] (const "a") (const "b")

-- an input equation, and its symmetric version
#guard equal [(const "a", const "b")] (const "a") (const "b")
#guard equal [(const "a", const "b")] (const "b") (const "a")

-- transitivity
#guard equal [(const "a", const "b"), (const "b", const "c")] (const "a") (const "c")

-- congruence: `a = b` implies `f(a) = f(b)`
#guard equal [(const "a", const "b")] (app "f" [const "a"]) (app "f" [const "b"])

/-! ## Slots -/

-- a variable is only equal to itself
#guard equal [] (var x) (var x)
#guard !equal [] (var x) (var y)

#guard equal [(var x, var y)] (var z) (var w)
#guard !equal [(var x, var x)] (var z) (var w)

-- equations hold under any renaming of their slots:
-- `f(x, y) = g(x, y)` implies `f(y, z) = g(y, z)`
#guard equal [(app "f" [var x, var y], app "g" [var x, var y])]
  (app "f" [var y, var z]) (app "g" [var y, var z])

-- ... but only if the renaming is applied consistently on both sides.
#guard !equal [(app "f" [var x, var y], app "g" [var x, var y])]
  (app "f" [var x, var y]) (app "g" [var y, var x])

/-! ## Alpha-equivalence -/

-- `λx. x = λy. y`
#guard equal [] (lam x (var x)) (lam y (var y))

-- `λx. f(x, z) = λy. f(y, z)`
#guard equal [] (lam x (app "f" [var x, var z])) (lam y (app "f" [var y, var z]))

-- free slots still matter: `λx. f(x, y) ≠ λx. f(x, z)`
#guard !equal [] (lam x (app "f" [var x, var y])) (lam x (app "f" [var x, var z]))

/-! ## Symmetries -/

-- commutativity of `+`, stated once for `x` and `y`
def comm : Input := [(app "+" [var x, var y], app "+" [var y, var x])]

#guard equal comm (app "+" [var x, var y]) (app "+" [var y, var x])
#guard equal comm (app "+" [var y, var z]) (app "+" [var z, var y])
#guard !equal [] (app "+" [var x, var y]) (app "+" [var y, var x])

/-! ## Redundant slots -/

-- `f(x) = c` means `f` ignores its argument, so the slot `x` gets shrunk away.
def ignore : Input := [(app "f" [var x], const "c")]

#guard equal ignore (app "f" [var y]) (const "c")
#guard equal ignore (app "f" [var x]) (app "f" [var y])

end Slotted.Examples
