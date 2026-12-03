import SlottedLean.Types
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
  group: Subgroup (Equiv.Perm (Fin arity))
  leader: AppliedId

structure SlottedEGraph where
  uf: List Class
  hashcons: Std.HashMap Node AppliedId

  H_uf_down: ∀ i (h: i < uf.length), uf[i].leader.id ≤ i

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

theorem apply_uf_entry_id (x leader: AppliedId) : (apply_uf_entry x leader).id = leader.id := by
  unfold apply_uf_entry
  split <;> rfl

def find (eg: SlottedEGraph) (x: AppliedId) : AppliedId :=
  -- early return for out-of-bounds case. should be dead code.
  if H_outofbounds: x.id ≥ eg.uf.length then x else
  have H_inbounds : x.id < eg.uf.length := Nat.lt_of_not_ge H_outofbounds

  let y := eg.uf[x.id].leader

  if x.id = y.id then x
  else find eg (apply_uf_entry x y)
termination_by x.id
decreasing_by
  let _Hdown := eg.H_uf_down _ H_inbounds
  rw [apply_uf_entry_id]
  grind

def add_node (eg: SlottedEGraph) (n: Node) : SlottedEGraph × AppliedId := sorry

def union (eg: SlottedEGraph) (x y: AppliedId) : SlottedEGraph :=
  let x := find eg x
  let y := find eg y
  if x.id == y.id then sorry -- symmetry
  else sorry -- UF move

def is_eq (eg: SlottedEGraph) (x y: AppliedId): Bool :=
  let x := find eg x
  let y := find eg y
  x == y -- TODO: respect groups!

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
