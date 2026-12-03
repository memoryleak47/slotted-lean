module

public import SlottedLean.EGraph

@[expose] public section

/-! Definitions for the soundness proof: well-formedness, and the proof-carrying soundness invariant.

The soundness invariant `SoundInv` assigns a representative term `rep i` to each e-class `i`.
The free slots `0, ..., arity-1` of `rep i` are the positions of the e-class,
i.e. the applied-id `i[args]` stands for `rep i` with each position `j` renamed to `args[j]`.
`rep i` might contain further free slots, e.g. after shrinking, but these are irrelevant.
Every fact the e-graph stores (union-find entries, symmetries, hashcons entries) comes with a `Proof`.
-/

namespace Slotted

/-! ## Renamings -/

-- The free slots of a term.
def free_slots : Term → List Slot
  | Term.Var v => [v]
  | Term.Bind v t => (free_slots t).filter (· ≠ v)
  | Term.App _ args => args.attach.flatMap fun ⟨t, _⟩ => free_slots t

-- A renaming mapping `src[i]` to `tgt[i]`, if both `src` and `tgt` don't contain duplicates.
-- All other slots are mapped somehow, to make it a bijection.
def Renaming.extend : List Slot → List Slot → Renaming
  | s :: ss, t :: ts =>
    let m := Renaming.extend ss ts
    m.trans (flip (m s) t)
  | _, _ => Equiv.refl _

-- Instantiates the representative `rep` of an e-class with `args`, i.e. renames position `j` to `args[j]`.
def inst (rep: Term) (args: List Slot) : Term :=
  rename (Renaming.extend (List.range args.length) args) rep

-- The term represented by the e-node `n`, given representatives for all e-classes.
def node_term (rep: Id → Term) : Node → Term
  | Node.Var s => Term.Var s
  | Node.Bind v x => Term.Bind v (inst (rep x.id) x.args)
  | Node.App f xs => Term.App f (xs.map fun x => inst (rep x.id) x.args)

/-! ## Well-formedness -/

def SlottedEGraph.num_classes (eg: SlottedEGraph) : ℕ := eg.uf.classes.length
def SlottedEGraph.cls (eg: SlottedEGraph) (i: Id) : Class := eg.uf.classes[i]!
def SlottedEGraph.arity (eg: SlottedEGraph) (i: Id) : ℕ := (eg.cls i).arity

-- `x` refers to an existing e-class, with the right number of distinct slots.
def Valid (eg: SlottedEGraph) (x: AppliedId) : Prop :=
  x.id < eg.num_classes ∧ x.args.Nodup ∧ x.args.length = eg.arity x.id

-- All slots of an e-node (including the bound one).
def Node.slots : Node → List Slot
  | Node.Var s => [s]
  | Node.Bind v x => v :: x.args
  | Node.App _ xs => xs.flatMap (·.args)

def Node.children : Node → List AppliedId
  | Node.Var _ => []
  | Node.Bind _ x => [x]
  | Node.App _ xs => xs

-- Structural invariants of the e-graph, which all operations preserve.
-- Most of them justify the `[]!` and `getD` calls, and the termination of the loops.
structure WF (eg: SlottedEGraph) : Prop where
  -- the leader is an e-class whose args are positions of `i`.
  leader_valid : ∀ i < eg.num_classes,
    let l := (eg.cls i).leader
    l.id < eg.num_classes ∧ l.args.Nodup ∧ l.args.length = eg.arity l.id ∧ ∀ j ∈ l.args, j < eg.arity i
  -- an e-class which is its own leader uses the identity.
  leader_self : ∀ i < eg.num_classes, (eg.cls i).leader.id = i → (eg.cls i).leader.args = List.range (eg.arity i)
  -- union-find chains decrease `(arity, id)` lexicographically.
  leader_decreasing : ∀ i < eg.num_classes,
    let l := (eg.cls i).leader
    l.id ≠ i → eg.arity l.id < eg.arity i ∨ (eg.arity l.id = eg.arity i ∧ l.id < i)
  -- groups consist of permutations of the positions, and contain the identity.
  group_perm : ∀ i < eg.num_classes, ∀ p ∈ (eg.cls i).group.perms, p.Perm (List.range (eg.arity i))
  group_id : ∀ i < eg.num_classes, List.range (eg.arity i) ∈ (eg.cls i).group.perms
  group_closed : ∀ i < eg.num_classes, ∀ a ∈ (eg.cls i).group.perms, ∀ b ∈ (eg.cls i).group.perms,
    compose a b ∈ (eg.cls i).group.perms
  -- hashcons entries refer to existing e-classes.
  hashcons_valid : ∀ (n: Node) x, eg.hashcons[n]? = some x → Valid eg x ∧ ∀ c ∈ n.children, Valid eg c
  -- hashcons entries only use slots of their e-node.
  hashcons_slots : ∀ (n: Node) x, eg.hashcons[n]? = some x → ∀ s ∈ x.args, s ∈ n.slots

/-! ## The soundness invariant -/

structure SoundInv (input: Input) (eg: SlottedEGraph) : Type where
  rep : Id → Term
  -- slots of `rep i` other than its positions are irrelevant.
  irrelevant : ∀ i, i < eg.num_classes → ∀ (m m' : Renaming), (∀ j < eg.arity i, m j = m' j) →
    Proof input (rename m (rep i)) (rename m' (rep i))
  -- each union-find entry is sound.
  leader : ∀ i, i < eg.num_classes → ∀ args : List Slot, args.Nodup → args.length = eg.arity i →
    Proof input (inst (rep i) args)
      (inst (rep (eg.cls i).leader.id) (apply_uf_entry ⟨i, args⟩ (eg.cls i).leader).args)
  -- each group element is a symmetry.
  group : ∀ i, i < eg.num_classes → ∀ p, p ∈ (eg.cls i).group.perms →
    ∀ args : List Slot, args.Nodup → args.length = eg.arity i →
    Proof input (inst (rep i) args) (inst (rep i) (p.map (args.getD · 0)))
  -- each hashcons entry is sound.
  hashcons : ∀ (n: Node) x, eg.hashcons[n]? = some x → Proof input (node_term rep n) (inst (rep x.id) x.args)

namespace SoundInv

variable {input: Input} {eg eg': SlottedEGraph}

-- The term represented by `x`.
def inst (I: SoundInv input eg) (x: AppliedId) : Term := Slotted.inst (I.rep x.id) x.args

-- `I'` keeps the representatives of all e-classes of `I`.
def Extends (I: SoundInv input eg) (I': SoundInv input eg') : Prop :=
  ∀ i < eg.num_classes, I'.rep i = I.rep i

theorem Extends.inst_eq {I: SoundInv input eg} {I': SoundInv input eg'} (h: I.Extends I') {x: AppliedId}
    (hx: Valid eg x) : I'.inst x = I.inst x := by
  simp only [SoundInv.inst, h x.id hx.1]

end SoundInv

end Slotted
