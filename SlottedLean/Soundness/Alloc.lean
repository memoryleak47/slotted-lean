module

public import SlottedLean.Soundness.NodeSound

@[expose] public section

/-! Allocating a new e-class for an e-node, and inserting it into the hashcons, preserves the invariants. -/

namespace Slotted

variable {input: Input} {eg: SlottedEGraph}

/-! ## Helpers -/

theorem rename_refl : (t: Term) → rename (Equiv.refl _) t = t
  | Term.Var v => by simp [rename]
  | Term.Bind v t => by simp [rename, rename_refl t]
  | Term.App f args => by
    rw [rename_app]
    congr 1
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left (fun t _ => rename_refl t)

def irr_rename {t: Term} {S: List Slot} (I: Irr input t S) (e: Renaming) : Irr input (rename e t) (S.map e) :=
  fun m m' hm => by
    rw [← rename_trans, ← rename_trans]
    exact I _ _ (fun s hs => by simpa using hm (e s) (List.mem_map_of_mem hs))

theorem node_term_congr {rep rep': Id → Term} : (n: Node) → (∀ c ∈ n.children, rep c.id = rep' c.id) →
    node_term rep n = node_term rep' n
  | Node.Var _, _ => rfl
  | Node.Bind v x, h => by simp [node_term, h x (by simp [Node.children])]
  | Node.App f xs, h => by
    simp only [node_term, Term.App.injEq, true_and]
    exact List.map_congr_left (fun x hx => by rw [h x hx])

def irr_inst_list (I: SoundInv input eg) {S: List Slot} : (xs: List AppliedId) → (∀ c ∈ xs, Valid eg c) →
    (∀ c ∈ xs, ∀ s ∈ c.args, s ∈ S) → ∀ m m' : Renaming, (∀ s ∈ S, m s = m' s) →
    ProofList input ((xs.map fun x => inst (I.rep x.id) x.args).map (rename m ·))
      ((xs.map fun x => inst (I.rep x.id) x.args).map (rename m' ·))
  | [], _, _, _, _, _ => ProofList.nil
  | x :: xs, hv, hs, m, m', hm =>
    have hx := hv x List.mem_cons_self
    ProofList.cons ((irr_inst hx.2.1 (I.irr hx)) m m' (fun s h => hm s (hs x List.mem_cons_self s h)))
      (irr_inst_list I xs (fun c hc => hv c (List.mem_cons_of_mem _ hc))
        (fun c hc => hs c (List.mem_cons_of_mem _ hc)) m m' hm)

-- Only the slots of `n` which aren't bound by it matter for its term.
def irr_node_term (I: SoundInv input eg) : (n: Node) → NodeValid eg n →
    Irr input (node_term I.rep n) (n.slots.filter (· ∉ n.bound_slots))
  | Node.Var s, _ => (irr_var s).mono (fun s hs => by simp_all [Node.slots, Node.bound_slots])
  | Node.Bind v x, h =>
    have hx : Valid eg x := h x (by simp [Node.children])
    (irr_bind v _ (irr_inst hx.2.1 (I.irr hx))).mono (fun s hs => by
      simp only [List.mem_filter, decide_eq_true_eq] at hs
      simp [Node.slots, Node.bound_slots, hs.1, hs.2])
  | Node.App f xs, h => fun m m' hm => by
    rw [node_term, rename_app, rename_app]
    exact Proof.CongApp f (irr_inst_list I xs h (fun c hc s hs => by
      simp [Node.slots, Node.bound_slots, List.mem_flatMap]; exact ⟨c, hc, hs⟩) m m' hm)

theorem getElem!_append_lt {l: List Class} {c: Class} {i: ℕ} (h: i < l.length) : (l ++ [c])[i]! = l[i]! := by
  simp [List.getElem?_append_left h]

theorem getElem!_append_self {l: List Class} {c: Class} : (l ++ [c])[l.length]! = c := by
  simp

/-! ## Allocating -/

-- The e-graph after allocating a new e-class with free slots `free` and group `G` for the e-node `shape`.
def alloc (eg: SlottedEGraph) (shape: Node) (free: List Slot) (G: PermGroup) : SlottedEGraph where
  uf := ⟨eg.uf.classes ++ [{ arity := free.length, group := G, leader := ⟨eg.uf.classes.length, List.range free.length⟩ }]⟩
  hashcons := eg.hashcons.insert shape ⟨eg.uf.classes.length, free⟩

-- The representative of the new e-class: the term of `shape`, with `free[j]` renamed to the position `j`.
def alloc_rep (I: SoundInv input eg) (shape: Node) (free: List Slot) : Term :=
  rename (Renaming.extend free (List.range free.length)) (node_term I.rep shape)

-- Only the positions of the new representative matter.
def alloc_rep_irr (I: SoundInv input eg) {shape: Node} {free: List Slot} (hfree: free.Nodup)
    (hirr: Irr input (node_term I.rep shape) free) : Irr input (alloc_rep I shape free) (List.range free.length) :=
  (irr_rename hirr (Renaming.extend free (List.range free.length))).mono (fun s hs => by
    simp only [List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    rw [extend_apply free (List.range free.length) hfree List.nodup_range (by simp) j hj]
    simpa using hj)

-- Instantiating the new representative with `free` yields the term of `shape` again.
def alloc_rep_inst (I: SoundInv input eg) {shape: Node} {free: List Slot} (hfree: free.Nodup)
    (hirr: Irr input (node_term I.rep shape) free) :
    Proof input (node_term I.rep shape) (inst (alloc_rep I shape free) free) := by
  have h := hirr (Equiv.refl _) ((Renaming.extend free (List.range free.length)).trans
    (Renaming.extend (List.range free.length) free)) (by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      have h1 := extend_apply free (List.range free.length) hfree List.nodup_range (by simp) j hj
      simp only [Equiv.refl_apply, Equiv.trans_apply, h1, List.getElem_range]
      exact (extend_range_apply hfree hj).symm)
  rw [rename_refl, rename_trans] at h
  exact h

section
variable {shape: Node} {free: List Slot} {G: PermGroup}

theorem alloc_num_classes : (alloc eg shape free G).num_classes = eg.num_classes + 1 := by
  simp [alloc, SlottedEGraph.num_classes]

theorem alloc_cls_lt {i: ℕ} (h: i < eg.num_classes) : (alloc eg shape free G).cls i = eg.cls i := by
  simp only [alloc, SlottedEGraph.cls]; exact getElem!_append_lt h

theorem alloc_cls_self : (alloc eg shape free G).cls eg.num_classes =
    { arity := free.length, group := G, leader := ⟨eg.num_classes, List.range free.length⟩ } := by
  simp only [alloc, SlottedEGraph.cls, SlottedEGraph.num_classes]; exact getElem!_append_self

theorem alloc_arity_lt {i: ℕ} (h: i < eg.num_classes) : (alloc eg shape free G).arity i = eg.arity i := by
  simp [SlottedEGraph.arity, alloc_cls_lt h]

theorem alloc_arity_self : (alloc eg shape free G).arity eg.num_classes = free.length := by
  simp [SlottedEGraph.arity, alloc_cls_self]

theorem valid_alloc {x: AppliedId} (hx: Valid eg x) : Valid (alloc eg shape free G) x :=
  ⟨by rw [alloc_num_classes]; exact Nat.lt_succ_of_lt hx.1, hx.2.1, by rw [alloc_arity_lt hx.1]; exact hx.2.2⟩

theorem alloc_lookup {n: Node} :
    (alloc eg shape free G).hashcons[n]? = if shape = n then some ⟨eg.num_classes, free⟩ else eg.hashcons[n]? := by
  simp [alloc, Std.HashMap.getElem?_insert, SlottedEGraph.num_classes]

end

-- The proof-carrying invariant after allocating.
def sound_alloc (I: SoundInv input eg) (hwf: WF eg) {shape: Node} (hshape: NodeValid eg shape)
    {free: List Slot} (hfree: free.Nodup) (hirr: Irr input (node_term I.rep shape) free) {G: PermGroup}
    (S: Syms input (alloc_rep I shape free) free.length G.perms) :
    SoundInv input (alloc eg shape free G) :=
  let R := alloc_rep I shape free
  let rep := fun i => if i = eg.num_classes then R else I.rep i
  have rep_lt : ∀ i < eg.num_classes, rep i = I.rep i := fun i hi => ite_eq_right (Nat.ne_of_lt hi)
  have rep_k : rep eg.num_classes = R := ite_eq_left rfl
  have hnt : node_term rep shape = node_term I.rep shape :=
    node_term_congr shape (fun c hc => rep_lt c.id (hshape c hc).1)
  let pR := alloc_rep_inst I hfree hirr
  { rep
    irrelevant := fun i hi m m' hm =>
      if hik : i = eg.num_classes then by
        subst hik
        rw [rep_k]
        have hirr' := alloc_rep_irr I hfree hirr
        exact hirr' m m' (fun s hs => hm s (by simpa [alloc_arity_self] using hs))
      else by
        have hi' : i < eg.num_classes := by rw [alloc_num_classes] at hi; omega
        rw [rep_lt i hi']
        exact I.irrelevant i hi' m m' (fun j hj => hm j (by rwa [alloc_arity_lt hi']))
    leader := fun i hi args hargs hlen =>
      if hik : i = eg.num_classes then by
        subst hik
        simp only [alloc_cls_self, apply_uf_entry]
        rw [alloc_arity_self] at hlen
        rw [range_map_getD hlen]
        exact Proof.Refl _
      else by
        have hi' : i < eg.num_classes := by rw [alloc_num_classes] at hi; omega
        have hl := (hwf.leader_valid i hi').1
        rw [alloc_cls_lt hi', rep_lt i hi', rep_lt _ hl]
        exact I.leader i hi' args hargs (by rwa [alloc_arity_lt hi'] at hlen)
    group := fun i hi p hp args hargs hlen =>
      if hik : i = eg.num_classes then by
        subst hik
        rw [rep_k]
        rw [alloc_cls_self] at hp
        rw [alloc_arity_self] at hlen
        exact S p hp args hargs hlen
      else by
        have hi' : i < eg.num_classes := by rw [alloc_num_classes] at hi; omega
        rw [rep_lt i hi']
        rw [alloc_cls_lt hi'] at hp
        exact I.group i hi' p hp args hargs (by rwa [alloc_arity_lt hi'] at hlen)
    hashcons := fun n x h =>
      if hn : shape = n then by
        subst hn
        rw [alloc_lookup, ite_eq_left rfl] at h
        cases h
        show Proof input (node_term rep shape) (inst (rep eg.num_classes) free)
        rw [hnt, rep_k]
        exact pR
      else by
        rw [alloc_lookup, ite_eq_right hn] at h
        obtain ⟨hx, hc⟩ := hwf.hashcons_valid n x h
        rw [node_term_congr n (fun c hc' => rep_lt c.id (hc c hc').1)]
        show Proof input (node_term I.rep n) (inst (rep x.id) x.args)
        rw [rep_lt x.id hx.1]
        exact I.hashcons n x h }

theorem wf_alloc (hwf: WF eg) {shape: Node} (hshape: NodeValid eg shape) {free: List Slot} (hfree: free.Nodup)
    (hfs: ∀ s ∈ free, s ∈ shape.slots) {G: PermGroup} (hG: AllPerm free.length G.perms)
    (hid: List.range free.length ∈ G.perms)
    (hclosed: ∀ a ∈ G.perms, ∀ b ∈ G.perms, compose a b ∈ G.perms) : WF (alloc eg shape free G) := by
  have lt_k : ∀ {i}, i < (alloc eg shape free G).num_classes → i ≠ eg.num_classes → i < eg.num_classes := by
    intro i hi hik; rw [alloc_num_classes] at hi; omega
  have k_lt : eg.num_classes < (alloc eg shape free G).num_classes := by rw [alloc_num_classes]; omega
  constructor
  · intro i hi
    by_cases hik : i = eg.num_classes
    · subst hik
      simp only [alloc_cls_self, alloc_arity_self]
      exact ⟨k_lt, List.nodup_range, by simp, fun j hj => by simpa using hj⟩
    · have hi' := lt_k hi hik
      obtain ⟨h1, h2, h3, h4⟩ := hwf.leader_valid i hi'
      simp only [alloc_cls_lt hi', alloc_arity_lt hi', alloc_arity_lt h1]
      exact ⟨Nat.lt_trans h1 (by rw [alloc_num_classes]; omega), h2, h3, h4⟩
  · intro i hi
    by_cases hik : i = eg.num_classes
    · subst hik; simp [alloc_cls_self, alloc_arity_self]
    · have hi' := lt_k hi hik
      simp only [alloc_cls_lt hi', alloc_arity_lt hi']
      exact hwf.leader_self i hi'
  · intro i hi
    by_cases hik : i = eg.num_classes
    · subst hik; simp [alloc_cls_self]
    · have hi' := lt_k hi hik
      have h1 := (hwf.leader_valid i hi').1
      simp only [alloc_cls_lt hi', alloc_arity_lt hi', alloc_arity_lt h1]
      exact hwf.leader_decreasing i hi'
  · intro i hi p hp
    by_cases hik : i = eg.num_classes
    · subst hik
      simp only [alloc_cls_self] at hp
      rw [alloc_arity_self]
      exact hG p hp
    · have hi' := lt_k hi hik
      rw [alloc_cls_lt hi'] at hp
      rw [alloc_arity_lt hi']
      exact hwf.group_perm i hi' p hp
  · intro i hi
    by_cases hik : i = eg.num_classes
    · subst hik; simp only [alloc_cls_self, alloc_arity_self]; exact hid
    · have hi' := lt_k hi hik
      simp only [alloc_cls_lt hi', alloc_arity_lt hi']
      exact hwf.group_id i hi'
  · intro i hi
    by_cases hik : i = eg.num_classes
    · subst hik; simp only [alloc_cls_self]; exact hclosed
    · have hi' := lt_k hi hik
      simp only [alloc_cls_lt hi']
      exact hwf.group_closed i hi'
  · intro n x h
    rw [alloc_lookup] at h
    split at h
    · rename_i hn
      subst hn
      cases h
      exact ⟨⟨k_lt, hfree, by rw [alloc_arity_self]⟩, fun c hc => valid_alloc (hshape c hc)⟩
    · obtain ⟨hx, hc⟩ := hwf.hashcons_valid n x h
      exact ⟨valid_alloc hx, fun c h' => valid_alloc (hc c h')⟩
  · intro n x h
    rw [alloc_lookup] at h
    split at h
    · rename_i hn
      subst hn
      cases h
      exact hfs
    · exact hwf.hashcons_slots n x h

end Slotted
