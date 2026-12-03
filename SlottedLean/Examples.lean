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

/-! ## Rebuilding

These need rebuilding: the terms are added before the union which makes them congruent.
Note that `equate_all` processes the equations from first to last.
-/

-- `f(a) = c`, `f(b) = d`, then `a = b` implies `c = d`.
#guard equal [(app "f" [const "a"], const "c"), (app "f" [const "b"], const "d"), (const "a", const "b")]
  (const "c") (const "d")

-- congruence propagates upwards: `g(f(a)) = c`, `g(f(b)) = d`, then `a = b` implies `c = d`.
#guard equal [(app "g" [app "f" [const "a"]], const "c"),
              (app "g" [app "f" [const "b"]], const "d"),
              (const "a", const "b")]
  (const "c") (const "d")

-- with slots: `f(x, a) = c(x)`, `f(x, b) = d(x)`, then `a = b` implies `c(y) = d(y)`.
#guard equal [(app "f" [var x, const "a"], app "c" [var x]),
              (app "f" [var x, const "b"], app "d" [var x]),
              (const "a", const "b")]
  (app "c" [var y]) (app "d" [var y])

-- under a binder: `λx. f(x, a) = c`, `λx. f(x, b) = d`, then `a = b` implies `c = d`.
#guard equal [(lam x (app "f" [var x, const "a"]), const "c"),
              (lam x (app "f" [var x, const "b"]), const "d"),
              (const "a", const "b")]
  (const "c") (const "d")

-- slots can vanish during rebuilding: `g(f(x)) = h(x)`, then `f(x) = c`.
-- Now `g(f(x)) = g(c)` doesn't depend on `x`, so neither does `h(x)`.
def vanish : Input := [(app "g" [app "f" [var x]], app "h" [var x]), (app "f" [var x], const "c")]

#guard equal vanish (app "h" [var x]) (app "h" [var y])
#guard equal vanish (app "h" [var y]) (app "g" [const "c"])

-- without `a = b`, nothing happens.
#guard !equal [(app "f" [const "a"], const "c"), (app "f" [const "b"], const "d")]
  (const "c") (const "d")

/-! ## Strong shapes

With `g(x, y) = g(y, x)`, the e-class of `g` has the symmetry `[x, y] ↦ [y, x]`.
So `f(g(x, y), g(y, x))` and `f(g(x, y), g(x, y))` are equal.
Their weak shapes `f(id[0, 1], id[1, 0])` and `f(id[0, 1], id[0, 1])` differ though,
only the strong shape (minimal over all group-equivalent variants) identifies them.
-/

def g_comm : Input := [(app "g" [var x, var y], app "g" [var y, var x])]

#guard equal g_comm
  (app "f" [app "g" [var x, var y], app "g" [var y, var x]])
  (app "f" [app "g" [var x, var y], app "g" [var x, var y]])

-- without the symmetry, they are different.
#guard !equal []
  (app "f" [app "g" [var x, var y], app "g" [var y, var x]])
  (app "f" [app "g" [var x, var y], app "g" [var x, var y]])

-- the symmetry can also be discovered during rebuilding:
-- `f(g(x, y), g(y, x)) = c(x, y)` is added first, then `g` becomes symmetric.
-- Now `f(g(x, y), g(y, x))` is symmetric in `x` and `y`, and thus `c` as well.
#guard equal [(app "f" [app "g" [var x, var y], app "g" [var y, var x]], app "c" [var x, var y]),
              (app "g" [var x, var y], app "g" [var y, var x])]
  (app "c" [var x, var y]) (app "c" [var y, var x])

#guard !equal [(app "f" [app "g" [var x, var y], app "g" [var y, var x]], app "c" [var x, var y])]
  (app "c" [var x, var y]) (app "c" [var y, var x])

-- symmetries survive merging e-classes: `g` is added first (smaller id), then `f` becomes symmetric,
-- then the e-class of `f` is merged into the one of `g`, which thus has to inherit the symmetry.
def merge_sym : Input := [(app "g" [var x, var y], app "g" [var x, var y]),
                          (app "f" [var x, var y], app "f" [var y, var x]),
                          (app "g" [var x, var y], app "f" [var x, var y])]

#guard equal merge_sym (app "f" [var x, var y]) (app "f" [var y, var x])
#guard equal merge_sym (app "g" [var x, var y]) (app "g" [var y, var x])

end Slotted.Examples
