import SlottedLean.Types
import SlottedLean.PermGroup

namespace Slotted

abbrev Id := ℕ

structure AppliedId where
  id: Id
  args: List Slot
  H_args_nodup: args.Nodup
deriving BEq, Hashable

structure Class where
  arity: ℕ
  group: PermGroup arity
  leader: AppliedId

structure UnionFind where
  classes: List Class

  -- Each union-find step either strictly decreases the number of slots,
  -- or keeps it and points to a smaller-or-equal id (equal means `i` is its own leader).
  H_uf_down: ∀ i (h: i < classes.length),
    classes[i].leader.args.length < classes[i].arity ∨
    (classes[i].leader.args.length = classes[i].arity ∧ classes[i].leader.id ≤ i)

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

namespace UnionFind

def empty : UnionFind where
  classes := []
  H_uf_down := by grind

def find (uf: UnionFind) (x: AppliedId) : AppliedId :=
  -- early return for out-of-bounds case. should be dead code.
  if H_outofbounds: x.id ≥ uf.classes.length then x else
  have H_inbounds : x.id < uf.classes.length := Nat.lt_of_not_ge H_outofbounds

  let c := uf.classes[x.id]
  -- early return for arity mismatch. should be dead code.
  if H_arity_neq: x.args.length ≠ c.arity then x else
  have H_arity : x.args.length = c.arity := Classical.not_not.mp H_arity_neq

  let y := c.leader
  if x.id = y.id then x
  else find uf (apply_uf_entry x y)
-- lexicographic: first the number of slots, then the id.
termination_by (x.args.length, x.id)
decreasing_by
  have Hdown := uf.H_uf_down _ H_inbounds
  have Hid : (apply_uf_entry x y).id = y.id := by
    unfold apply_uf_entry
    split <;> rfl
  have Hlen : (apply_uf_entry x y).args.length ≤ y.args.length := by
    unfold apply_uf_entry
    split <;> simp
  simp only [Prod.lex_def]
  grind

-- Allocates a new e-class with the given arity and group, which is its own leader.
def allocate_class (uf: UnionFind) (arity: ℕ) (group: PermGroup arity) : UnionFind × Id :=
  let k := uf.classes.length
  let c : Class := { arity, group, leader := ⟨k, List.range arity, List.nodup_range⟩ }
  ({ classes := uf.classes ++ [c], H_uf_down := sorry }, k)

-- Removes the slots of `x` not occuring in `keep` (and their orbits) from the e-class of `x`.
-- Returns `none` if there is nothing to shrink, otherwise the new union-find and the canonical `x`.
def shrink (uf: UnionFind) (x: AppliedId) (keep: List Slot) : Option (UnionFind × AppliedId) :=
  let x := find uf x

  have H_inbounds : x.id < uf.classes.length := sorry
  let c := uf.classes[x.id]

  -- the slots of `x` not occuring in `keep`.
  let redundants : List Slot := x.args.filter (· ∉ keep)
  -- nothing to shrink.
  if redundants.isEmpty then none else
  -- their positions within `x.args`.
  let redundants : List (Fin c.arity) := redundants.map (fun a => ⟨x.args.idxOf a, sorry⟩)
  -- closed under the group of `c`.
  let redundants : List (Fin c.arity) := (redundants.flatMap (orbit c.group)).dedup
  let kept : List (Fin c.arity) := (List.finRange c.arity).filter (· ∉ redundants)
  let (uf, c') := allocate_class uf kept.length (restrict_group c.group kept)
  -- make `x.id` point to `c'`, passing along only the `kept` slots.
  let leader : AppliedId := ⟨c', kept.map (·.val), sorry⟩
  let uf : UnionFind := {
    classes := uf.classes.set x.id { c with leader },
    H_uf_down := sorry
  }
  some (uf, find uf x)

-- Removes the slots of `x` not occuring in `y` (and their orbits) from the e-class of `x`.
-- Returns `none` if there is nothing to shrink.
def shrink_directed (uf: UnionFind) (x y: AppliedId) : Option (UnionFind × AppliedId × AppliedId) :=
  let y := find uf y
  match shrink uf x y.args with
  | some (uf, x) => some (uf, x, find uf y)
  | none => none

-- Shrinks `x` and `y` until both use the same set of slots.
-- The results are canonical w.r.t. `find` in the returned union-find.
-- The returned `Bool` states whether anything was shrunk, i.e. whether the union-find was changed.
def shrink_union (uf: UnionFind) (x y: AppliedId) : UnionFind × AppliedId × AppliedId × Bool :=
  match shrink_directed uf x y with
  | some (uf, x, y) => let (uf, x, y, _) := shrink_union uf x y; (uf, x, y, true)
  | none =>
  match shrink_directed uf y x with
  | some (uf, y, x) => let (uf, x, y, _) := shrink_union uf x y; (uf, x, y, true)
  | none => (uf, find uf x, find uf y, false)
-- each `shrink_directed` call removes at least one slot.
termination_by x.args.length + y.args.length
decreasing_by all_goals sorry

-- Unions `x` and `y`.
-- Returns whether the union-find was changed.
def union (uf: UnionFind) (x y: AppliedId) : UnionFind × Bool :=
  let (uf, x, y, shrunk) := shrink_union uf x y

  if x.id = y.id then
    -- symmetry: add `perm_between x y` as a generator to the group of `x.id`.
    -- early return for out-of-bounds case. should be dead code.
    if H_outofbounds: x.id ≥ uf.classes.length then (uf, shrunk) else
    have H_inbounds : x.id < uf.classes.length := Nat.lt_of_not_ge H_outofbounds

    let c := uf.classes[x.id]
    match perm_between c.arity x y with
    | none => (uf, shrunk) -- should be dead code, as `x` and `y` use the same slots after shrinking.
    | some ⟨p, _⟩ =>
      -- the symmetry is already known.
      if c.group.perms.contains p then (uf, shrunk) else
      let c' : Class := { c with group := add_generator c.group p }
      ({ classes := uf.classes.set x.id c',
         H_uf_down := by
           intro i hi
           simp only [List.length_set] at hi
           rw [List.getElem_set]
           split
           · next H_eq =>
             subst H_eq
             exact uf.H_uf_down x.id H_inbounds
           · exact uf.H_uf_down i hi }, true)
  else
    -- UF move: the larger id `a` points to the smaller id `b`.
    let (a, b) := if x.id < y.id then (y, x) else (x, y)
    -- early return for out-of-bounds case. should be dead code.
    if H_outofbounds: a.id ≥ uf.classes.length then (uf, shrunk) else
    have H_inbounds : a.id < uf.classes.length := Nat.lt_of_not_ge H_outofbounds

    let c := uf.classes[a.id]
    -- `a.id[a.args] = b.id[b.args]`, so the new leader of `a.id` is `b.id`,
    -- applied to the positions of `b.args` within `a.args`.
    let leader : AppliedId := ⟨b.id, b.args.map (a.args.idxOf ·), sorry⟩
    ({ classes := uf.classes.set a.id { c with leader },
       H_uf_down := sorry }, true)

-- All versions of `x` that are equivalent to it via the permutation group of its e-class.
-- `x` is expected to be canonical.
def applied_id_variants (uf: UnionFind) (x: AppliedId) : List AppliedId :=
  -- early return for out-of-bounds case. should be dead code.
  if H_outofbounds: x.id ≥ uf.classes.length then [x] else
  have H_inbounds : x.id < uf.classes.length := Nat.lt_of_not_ge H_outofbounds

  let c := uf.classes[x.id]
  c.group.perms.toList.map fun p =>
    ⟨x.id, (List.finRange c.arity).map (fun j => x.args.getD (p.v[j]).val 0), sorry⟩

def is_eq (uf: UnionFind) (x y: AppliedId): Bool :=
  let x := find uf x
  let y := find uf y
  if x.id ≠ y.id then false else
  -- early return for out-of-bounds case. should be dead code.
  if H_outofbounds: x.id ≥ uf.classes.length then false else
  have H_inbounds : x.id < uf.classes.length := Nat.lt_of_not_ge H_outofbounds

  let c := uf.classes[x.id]
  match perm_between c.arity x y with
  | none => false
  | some ⟨p, _⟩ => c.group.perms.contains p

end UnionFind

end Slotted
