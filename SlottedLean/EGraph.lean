import SlottedLean.Types
import SlottedLean.PermGroup
import Std.Data.HashMap

namespace Slotted

abbrev Id := ℕ

structure AppliedId where
  id: Id
  args: List Slot
  H_args_nodup: args.Nodup
deriving BEq, Hashable

inductive Node where
  | Var : Slot -> Node
  | Bind : Slot -> AppliedId -> Node
  | App : String -> List AppliedId -> Node
deriving BEq, Hashable

structure Class where
  arity: ℕ
  group: PermGroup arity
  leader: AppliedId

structure SlottedEGraph where
  uf: List Class
  hashcons: Std.HashMap Node AppliedId

  -- Each union-find step either strictly decreases the number of slots,
  -- or keeps it and points to a smaller-or-equal id (equal means `i` is its own leader).
  H_uf_down: ∀ i (h: i < uf.length),
    uf[i].leader.args.length < uf[i].arity ∨
    (uf[i].leader.args.length = uf[i].arity ∧ uf[i].leader.id ≤ i)

def empty_SlottedEGraph : SlottedEGraph where
  uf := []
  hashcons := ∅
  H_uf_down := by grind

-- Canonizes `x` using the union-find entry `x.id ↦ leader`.
-- The slots in `leader.args` are indices into `x.args`.
def apply_uf_entry (x leader: AppliedId) : AppliedId :=
  -- early return if `leader.args` refers to a slot index outside of `x.args`. should be dead code.
  if H_args_outofbounds: ¬ ∀ i ∈ leader.args, i < x.args.length then ⟨leader.id, [], List.nodup_nil⟩ else
  have H_args_inbounds : ∀ i ∈ leader.args, i < x.args.length := Classical.not_not.mp H_args_outofbounds

  let args' := leader.args.attach.map (fun ⟨i, hi⟩ => x.args[i]'(H_args_inbounds i hi))
  have H_args'_nodup : args'.Nodup := by
    apply List.Nodup.map_on _ (List.nodup_attach.mpr leader.H_args_nodup)
    rintro ⟨i, hi⟩ _ ⟨j, hj⟩ _ h
    simpa using (List.Nodup.getElem_inj_iff x.H_args_nodup).mp h
  ⟨leader.id, args', H_args'_nodup⟩

def find (eg: SlottedEGraph) (x: AppliedId) : AppliedId :=
  -- early return for out-of-bounds case. should be dead code.
  if H_outofbounds: x.id ≥ eg.uf.length then x else
  have H_inbounds : x.id < eg.uf.length := Nat.lt_of_not_ge H_outofbounds

  let c := eg.uf[x.id]
  -- early return for arity mismatch. should be dead code.
  if H_arity_neq: x.args.length ≠ c.arity then x else
  have H_arity : x.args.length = c.arity := Classical.not_not.mp H_arity_neq

  let y := c.leader
  if x.id = y.id then x
  else find eg (apply_uf_entry x y)
-- lexicographic: first the number of slots, then the id.
termination_by (x.args.length, x.id)
decreasing_by
  have Hdown := eg.H_uf_down _ H_inbounds
  have Hid : (apply_uf_entry x y).id = y.id := by
    unfold apply_uf_entry
    split <;> rfl
  have Hlen : (apply_uf_entry x y).args.length ≤ y.args.length := by
    unfold apply_uf_entry
    split <;> simp
  simp only [Prod.lex_def]
  grind

-- for an input like `perm_between 3 id3[x, y, z] id3[y, x, z]`
-- it should return `Some [0 -> 1, 1 -> 0, 2 -> 2]`.
-- i.e. it maps `i` to the position of `x.args[i]` within `y.args`.
-- Returns `none` if `x` or `y` don't have `arity` many args, or `y.args` is not a rearrangement of `x.args`.
def perm_between (arity: ℕ) (x y : AppliedId) :
    Option { p : Perm arity //
      x.args.length = arity ∧ y.args.length = arity ∧
      ∀ i : Fin arity, y.args[(p.v[i] : ℕ)]? = x.args[(i : ℕ)]? } :=
  if H_xlen_neq: x.args.length ≠ arity then none else
  if H_ylen_neq: y.args.length ≠ arity then none else
  if H_not_mem: ¬ ∀ s ∈ x.args, s ∈ y.args then none else
  have H_xlen : x.args.length = arity := Classical.not_not.mp H_xlen_neq
  have H_ylen : y.args.length = arity := Classical.not_not.mp H_ylen_neq
  have H_mem : ∀ s ∈ x.args, s ∈ y.args := Classical.not_not.mp H_not_mem

  -- `y.args[idx i] = x.args[i]`
  let idx (i: Fin arity) : Fin arity :=
    have : y.args.idxOf (x.args[(i : ℕ)]'(by omega)) < y.args.length :=
      List.idxOf_lt_length_of_mem (H_mem _ (List.getElem_mem _))
    ⟨y.args.idxOf (x.args[(i : ℕ)]'(by omega)), by omega⟩
  have H_idx : ∀ i, y.args[(idx i : ℕ)]'(by omega) = x.args[(i : ℕ)]'(by omega) := fun i =>
    List.getElem_idxOf _

  some ⟨{
    v := Vector.ofFn idx,
    H_inj := by
      intro i j h
      simp [Vector.get] at h
      have h' : x.args[(i : ℕ)]'(by omega) = x.args[(j : ℕ)]'(by omega) := by
        rw [← H_idx i, ← H_idx j]
        congr 1
        exact congrArg Fin.val h
      exact Fin.ext ((List.Nodup.getElem_inj_iff x.H_args_nodup).mp h')
  }, by
    refine ⟨H_xlen, H_ylen, fun i => ?_⟩
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), H_idx]⟩

def add_node (eg: SlottedEGraph) (n: Node) : SlottedEGraph × AppliedId := sorry

-- Allocates a new e-class with the given arity and group, which is its own leader.
def allocate_class (eg: SlottedEGraph) (arity: ℕ) (group: PermGroup arity) : SlottedEGraph × Id :=
  let k := eg.uf.length
  let c : Class := { arity, group, leader := ⟨k, List.range arity, List.nodup_range⟩ }
  ({ uf := eg.uf ++ [c], hashcons := eg.hashcons, H_uf_down := sorry }, k)

-- Removes the slots of `x` not occuring in `y` (and their orbits) from the e-class of `x`.
-- Returns `none` if there is nothing to shrink.
def shrink_directed (eg: SlottedEGraph) (x y: AppliedId) : Option (SlottedEGraph × AppliedId × AppliedId) :=
  let x := find eg x
  let y := find eg y

  have H_inbounds : x.id < eg.uf.length := sorry
  let c := eg.uf[x.id]

  -- the slots of `x` not occuring in `y`.
  let redundants : List Slot := x.args.filter (· ∉ y.args)
  -- nothing to shrink.
  if redundants.isEmpty then none else
  -- their positions within `x.args`.
  let redundants : List (Fin c.arity) := redundants.map (fun a => ⟨x.args.idxOf a, sorry⟩)
  -- closed under the group of `c`.
  let redundants : List (Fin c.arity) := (redundants.flatMap (orbit c.group)).dedup
  let kept : List (Fin c.arity) := (List.finRange c.arity).filter (· ∉ redundants)
  let (eg, c') := allocate_class eg kept.length (restrict_group c.group kept)
  -- make `x.id` point to `c'`, passing along only the `kept` slots.
  let leader : AppliedId := ⟨c', kept.map (·.val), sorry⟩
  let eg : SlottedEGraph := {
    uf := eg.uf.set x.id { c with leader },
    hashcons := eg.hashcons,
    H_uf_down := sorry
  }
  some (eg, find eg x, find eg y)

-- Shrinks `x` and `y` until both use the same set of slots.
-- The results are canonical w.r.t. `find` in the returned e-graph.
def shrink_union (eg: SlottedEGraph) (x y: AppliedId) : SlottedEGraph × AppliedId × AppliedId :=
  match shrink_directed eg x y with
  | some (eg, x, y) => shrink_union eg x y
  | none =>
  match shrink_directed eg y x with
  | some (eg, y, x) => shrink_union eg x y
  | none => (eg, find eg x, find eg y)
-- each `shrink_directed` call removes at least one slot.
termination_by x.args.length + y.args.length
decreasing_by all_goals sorry

def union (eg: SlottedEGraph) (x y: AppliedId) : SlottedEGraph :=
  let (eg, x, y) := shrink_union eg x y

  if x.id == y.id then sorry -- symmetry
  else sorry -- UF move

def is_eq (eg: SlottedEGraph) (x y: AppliedId): Bool :=
  let x := find eg x
  let y := find eg y
  if x.id ≠ y.id then false else
  -- early return for out-of-bounds case. should be dead code.
  if H_outofbounds: x.id ≥ eg.uf.length then false else
  have H_inbounds : x.id < eg.uf.length := Nat.lt_of_not_ge H_outofbounds

  let c := eg.uf[x.id]
  match perm_between c.arity x y with
  | none => false
  | some ⟨p, _⟩ => c.group.perms.contains p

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
