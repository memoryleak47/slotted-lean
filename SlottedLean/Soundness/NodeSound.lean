module

public import SlottedLean.Soundness.Node
public import SlottedLean.Soundness.IsEq

@[expose] public section

/-! Soundness of canonicalizing e-nodes, of their variants, and of their strong shapes. -/

namespace Slotted

variable {input: Input} {eg: SlottedEGraph}

-- All children of `n` are valid.
def NodeValid (eg: SlottedEGraph) (n: Node) : Prop := ∀ c ∈ n.children, Valid eg c

def SoundInv.irr (I: SoundInv input eg) {c: AppliedId} (hc: Valid eg c) :
    Irr input (I.rep c.id) (List.range c.args.length) :=
  fun m m' h => I.irrelevant c.id hc.1 m m' (fun j hj => h j (by simp [hc.2.2]; exact hj))

/-! ## Renaming e-nodes -/

def inst_rename_list (I: SoundInv input eg) (m: Renaming) : (xs: List AppliedId) → (∀ c ∈ xs, Valid eg c) →
    ProofList input ((xs.map fun x => inst (I.rep x.id) x.args).map (rename m ·))
      ((xs.map (·.map_slots m)).map fun x => inst (I.rep x.id) x.args)
  | [], _ => ProofList.nil
  | x :: xs, h =>
    ProofList.cons (inst_rename (h x List.mem_cons_self).2.1 (I.irr (h x List.mem_cons_self)) m)
      (inst_rename_list I m xs (fun c hc => h c (List.mem_cons_of_mem _ hc)))

-- Renaming the term of `n` is the same as renaming the slots of `n`.
def node_term_rename (I: SoundInv input eg) (m: Renaming) : (n: Node) → NodeValid eg n →
    Proof input (rename m (node_term I.rep n)) (node_term I.rep (n.map_slots m))
  | Node.Var s, _ => by
    show Proof input (rename m (Term.Var s)) _
    rw [rename_var]; exact Proof.Refl _
  | Node.Bind v x, h => by
    have hx : Valid eg x := h x (by simp [Node.children])
    rw [node_term, rename_bind]
    exact Proof.CongBind _ _ _ (inst_rename hx.2.1 (I.irr hx) m)
  | Node.App f xs, h => by
    rw [node_term, rename_app]
    exact Proof.CongApp f (inst_rename_list I m xs h)

/-! ## Canonicalizing e-nodes -/

theorem valid_canon (hwf: WF eg) {n: Node} (hn: NodeValid eg n) : NodeValid eg (canon_node eg n) := by
  cases n with
  | Var s => simp [canon_node, NodeValid, Node.children]
  | Bind v x =>
    simp only [canon_node, NodeValid, Node.children, List.mem_singleton, forall_eq]
    exact valid_find hwf x (hn x (by simp [Node.children]))
  | App f xs =>
    simp only [canon_node, NodeValid, Node.children, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact fun x hx => valid_find hwf x (hn x (by simpa [Node.children] using hx))

def find_list (I: SoundInv input eg) (hwf: WF eg) : (xs: List AppliedId) → (∀ c ∈ xs, Valid eg c) →
    ProofList input (xs.map fun x => inst (I.rep x.id) x.args) ((xs.map eg.uf.find).map fun x => inst (I.rep x.id) x.args)
  | [], _ => ProofList.nil
  | x :: xs, h =>
    ProofList.cons (sound_find I hwf x (h x List.mem_cons_self))
      (find_list I hwf xs (fun c hc => h c (List.mem_cons_of_mem _ hc)))

def sound_canon (I: SoundInv input eg) (hwf: WF eg) : (n: Node) → NodeValid eg n →
    Proof input (node_term I.rep n) (node_term I.rep (canon_node eg n))
  | Node.Var s, _ => Proof.Refl _
  | Node.Bind v x, h => Proof.CongBind _ _ _ (sound_find I hwf x (h x (by simp [Node.children])))
  | Node.App f xs, h => Proof.CongApp f (find_list I hwf xs h)

/-! ## Variants of e-nodes -/

theorem mem_applied_id_variants {x y: AppliedId} :
    y ∈ eg.uf.applied_id_variants x ↔ ∃ p ∈ (eg.cls x.id).group.perms, y = ⟨x.id, p.map (x.args.getD · 0)⟩ := by
  simp only [UnionFind.applied_id_variants, List.mem_map, Std.HashSet.mem_toList, SlottedEGraph.cls]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

theorem valid_applied_variant (hwf: WF eg) {x y: AppliedId} (hx: Valid eg x)
    (hy: y ∈ eg.uf.applied_id_variants x) : Valid eg y := by
  obtain ⟨p, hp, rfl⟩ := mem_applied_id_variants.mp hy
  have hperm : IsPerm (eg.arity x.id) p := hwf.group_perm x.id hx.1 p hp
  exact ⟨hx.1, hperm.variant_nodup hx.2.1 hx.2.2, hperm.variant_length⟩

def sound_applied_variant (I: SoundInv input eg) {x y: AppliedId} (hx: Valid eg x)
    (hy: y ∈ eg.uf.applied_id_variants x) : Proof input (I.inst x) (I.inst y) :=
  have hex : ∃ p ∈ (eg.cls x.id).group.perms.toList,
      (y.id == x.id && y.args == p.map (x.args.getD · 0)) = true := by
    obtain ⟨p, hp, rfl⟩ := mem_applied_id_variants.mp hy
    exact ⟨p, Std.HashSet.mem_toList.mpr hp, by simp⟩
  let ⟨p, hp, heq⟩ := find_witness _ _ hex
  have hy' : y = ⟨x.id, p.map (x.args.getD · 0)⟩ := by
    cases y; simp only [Bool.and_eq_true, beq_iff_eq] at heq; simp [heq]
  by
    rw [hy']
    exact I.group x.id hx.1 p (Std.HashSet.mem_toList.mp hp) x.args hx.2.1 hx.2.2

theorem mem_foldr_product (V: AppliedId → List AppliedId) :
    (xs ys: List AppliedId) →
    (ys ∈ xs.foldr (fun x acc => (V x).flatMap (fun x' => acc.map (x' :: ·))) [[]] ↔
      List.Forall₂ (fun x y => y ∈ V x) xs ys)
  | [], ys => by cases ys <;> simp
  | x :: xs, ys => by
    cases ys with
    | nil => simp
    | cons y ys => simp [mem_foldr_product V xs ys]

def variant_list (I: SoundInv input eg) : (xs ys: List AppliedId) → (∀ c ∈ xs, Valid eg c) →
    List.Forall₂ (fun x y => y ∈ eg.uf.applied_id_variants x) xs ys →
    ProofList input (xs.map fun x => inst (I.rep x.id) x.args) (ys.map fun x => inst (I.rep x.id) x.args)
  | [], [], _, _ => ProofList.nil
  | x :: xs, y :: ys, hv, h =>
    ProofList.cons (sound_applied_variant I (hv x List.mem_cons_self) (List.forall₂_cons.mp h).1)
      (variant_list I xs ys (fun c hc => hv c (List.mem_cons_of_mem _ hc)) (List.forall₂_cons.mp h).2)
  | [], _ :: _, _, h => absurd h (by simp)
  | _ :: _, [], _, h => absurd h (by simp)

-- A variant of `n` represents a provably equal term.
def sound_variant (I: SoundInv input eg) : (n v: Node) → NodeValid eg n → v ∈ node_variants eg.uf n →
    Proof input (node_term I.rep n) (node_term I.rep v)
  | Node.Var s, v, _, h => by
    simp only [node_variants, List.mem_singleton] at h
    subst h; exact Proof.Refl _
  | Node.Bind w x, Node.Bind w' y, hn, h => by
    have h' : y ∈ eg.uf.applied_id_variants x ∧ w = w' := by
      simpa [node_variants] using h
    obtain ⟨hy, rfl⟩ := h'
    exact Proof.CongBind _ _ _ (sound_applied_variant I (hn x (by simp [Node.children])) hy)
  | Node.Bind _ _, Node.Var _, _, h => absurd h (by simp [node_variants])
  | Node.Bind _ _, Node.App _ _, _, h => absurd h (by simp [node_variants])
  | Node.App f xs, Node.App g ys, hn, h => by
    have h' : ys ∈ xs.foldr (fun x acc => (eg.uf.applied_id_variants x).flatMap (fun x' => acc.map (x' :: ·))) [[]]
        ∧ f = g := by
      simpa [node_variants] using h
    obtain ⟨hys, rfl⟩ := h'
    exact Proof.CongApp f (variant_list I xs ys hn ((mem_foldr_product _ xs ys).mp hys))
  | Node.App _ _, Node.Var _, _, h => absurd h (by simp [node_variants])
  | Node.App _ _, Node.Bind _ _, _, h => absurd h (by simp [node_variants])

theorem forall₂_mem_right {R: α → β → Prop} {xs: List α} {ys: List β} (h: List.Forall₂ R xs ys) {y: β}
    (hy: y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | cons hr _ ih =>
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, h⟩ := ih hy; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem valid_variant (hwf: WF eg) {n v: Node} (hn: NodeValid eg n) (h: v ∈ node_variants eg.uf n) :
    NodeValid eg v := by
  cases n with
  | Var s => simp only [node_variants, List.mem_singleton] at h; subst h; exact hn
  | Bind w x =>
    simp only [node_variants, List.mem_map] at h
    obtain ⟨y, hy, rfl⟩ := h
    simp only [NodeValid, Node.children, List.mem_singleton, forall_eq]
    exact valid_applied_variant hwf (hn x (by simp [Node.children])) hy
  | App f xs =>
    simp only [node_variants, List.mem_map] at h
    obtain ⟨ys, hys, rfl⟩ := h
    have h2 := (mem_foldr_product _ xs ys).mp hys
    intro c hc
    obtain ⟨x, hx, hcx⟩ := forall₂_mem_right h2 hc
    exact valid_applied_variant hwf (hn x hx) hcx

theorem mem_applied_id_variants_self (hwf: WF eg) {x: AppliedId} (hx: Valid eg x) :
    x ∈ eg.uf.applied_id_variants x := by
  rw [mem_applied_id_variants]
  refine ⟨List.range (eg.arity x.id), hwf.group_id x.id hx.1, ?_⟩
  rw [range_map_getD hx.2.2]

-- `n` is one of its own variants, as every group contains the identity.
theorem mem_node_variants_self (hwf: WF eg) {n: Node} (hn: NodeValid eg n) : n ∈ node_variants eg.uf n := by
  cases n with
  | Var s => simp [node_variants]
  | Bind w x =>
    simp only [node_variants, List.mem_map]
    exact ⟨x, mem_applied_id_variants_self hwf (hn x (by simp [Node.children])), rfl⟩
  | App f xs =>
    simp only [node_variants, List.mem_map, Node.App.injEq, true_and, exists_eq_right]
    rw [mem_foldr_product]
    have : ∀ c ∈ xs, Valid eg c := hn
    clear hn
    induction xs with
    | nil => exact List.Forall₂.nil
    | cons x xs ih =>
      exact List.Forall₂.cons (mem_applied_id_variants_self hwf (this x List.mem_cons_self))
        (ih (fun c hc => this c (List.mem_cons_of_mem _ hc)))

/-! ## Strong shapes -/

theorem cmp_list_eq {cmp: α → α → Ordering} (h: ∀ a b, cmp a b = .eq → a = b) :
    (l1 l2: List α) → cmp_list cmp l1 l2 = .eq → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, e => by simp [cmp_list] at e
  | _ :: _, [], e => by simp [cmp_list] at e
  | a :: as, b :: bs, e => by
    simp only [cmp_list, Ordering.then_eq_eq] at e
    rw [h a b e.1, cmp_list_eq h as bs e.2]

theorem cmp_list_self {cmp: α → α → Ordering} (h: ∀ a, cmp a a = .eq) : (l: List α) → cmp_list cmp l l = .eq
  | [] => rfl
  | a :: as => by simp [cmp_list, h a, cmp_list_self h as]

theorem AppliedId.cmp_eq {x y: AppliedId} (e: x.cmp y = .eq) : x = y := by
  simp only [AppliedId.cmp, Ordering.then_eq_eq] at e
  have h1 := Std.LawfulEqOrd.eq_of_compare e.1
  have h2 := cmp_list_eq (fun a b h => Std.LawfulEqOrd.eq_of_compare h) _ _ e.2
  cases x; cases y; simp_all

theorem AppliedId.cmp_self (x: AppliedId) : x.cmp x = .eq := by
  simp [AppliedId.cmp, cmp_list_self (fun a => Std.compare_self)]

theorem Node.cmp_eq {a b: Node} (e: a.cmp b = .eq) : a = b := by
  cases a <;> cases b <;> simp only [Node.cmp, reduceCtorEq] at e
  · rw [Std.LawfulEqOrd.eq_of_compare e]
  · simp only [Ordering.then_eq_eq] at e
    rw [Std.LawfulEqOrd.eq_of_compare e.1, AppliedId.cmp_eq e.2]
  · simp only [Ordering.then_eq_eq] at e
    rw [Std.LawfulEqOrd.eq_of_compare e.1, cmp_list_eq (fun _ _ h => AppliedId.cmp_eq h) _ _ e.2]

theorem Node.cmp_self (a: Node) : a.cmp a = .eq := by
  cases a <;> simp [Node.cmp, AppliedId.cmp_self, cmp_list_self AppliedId.cmp_self]

theorem mem_strong_shape_all {uf: UnionFind} {n: Node} {slots: List Slot} (h: slots ∈ (strong_shape_all uf n).2) :
    ∃ v ∈ node_variants uf n, weak_shape v = ((strong_shape_all uf n).1, slots) := by
  have h' := h
  simp only [strong_shape_all, List.mem_map, List.mem_filter] at h'
  obtain ⟨⟨sh, sl⟩, ⟨⟨v, hv, hw⟩, hcmp⟩, rfl⟩ := h'
  refine ⟨v, hv, ?_⟩
  rw [hw]
  exact Prod.ext (Node.cmp_eq (beq_iff_eq.mp hcmp)) rfl

-- Computably finds the variant achieving the strong shape with the given slots.
def strong_shape_witness (uf: UnionFind) (n: Node) (slots: List Slot) (h: slots ∈ (strong_shape_all uf n).2) :
    {v // v ∈ node_variants uf n ∧ weak_shape v = ((strong_shape_all uf n).1, slots)} :=
  have hex : ∃ v ∈ node_variants uf n,
      ((weak_shape v).2 == slots && (weak_shape v).1.cmp (strong_shape_all uf n).1 == .eq) = true := by
    obtain ⟨v, hv, hw⟩ := mem_strong_shape_all h
    exact ⟨v, hv, by simp [hw, Node.cmp_self]⟩
  let ⟨v, hv, hp⟩ := find_witness _ _ hex
  ⟨v, hv, by
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [← Node.cmp_eq hp.2, ← hp.1]⟩

theorem foldl_min_mem (L: List (Node × List Slot)) (init: Node) :
    L.foldl (fun best s => if s.1.cmp best == .lt then s.1 else best) init ∈ init :: L.map (·.1) := by
  induction L generalizing init with
  | nil => simp
  | cons s L ih =>
    simp only [List.foldl_cons, List.map_cons]
    by_cases hc : (s.1.cmp init == .lt) = true
    · simp only [hc, ↓reduceIte]
      have := ih s.1
      simp only [List.mem_cons] at this ⊢
      tauto
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]
      have := ih init
      simp only [List.mem_cons] at this ⊢
      tauto

-- If `n` is among its variants, the strong shape is achieved by at least one slot list.
theorem strong_shape_all_ne_nil {uf: UnionFind} {n: Node} (hself: n ∈ node_variants uf n) :
    (strong_shape_all uf n).2 ≠ [] := by
  have hbest := foldl_min_mem ((node_variants uf n).map weak_shape) (weak_shape n).1
  have : ∃ v ∈ node_variants uf n, (weak_shape v).1 = (strong_shape_all uf n).1 := by
    simp only [List.mem_cons, List.map_map, List.mem_map, Function.comp] at hbest
    rcases hbest with h | ⟨v, hv, h⟩
    · exact ⟨n, hself, h.symm⟩
    · exact ⟨v, hv, h⟩
  obtain ⟨v, hv, hvb⟩ := this
  intro hnil
  have hmem : (weak_shape v).2 ∈ (strong_shape_all uf n).2 := by
    simp only [strong_shape_all, List.mem_map, List.mem_filter]
    refine ⟨weak_shape v, ⟨⟨v, hv, rfl⟩, ?_⟩, rfl⟩
    rw [beq_iff_eq, hvb]
    exact Node.cmp_self _
  rw [hnil] at hmem
  simp at hmem

theorem headD_mem {l: List α} {d: α} (h: l ≠ []) : l.headD d ∈ l := by
  cases l with
  | nil => contradiction
  | cons a l => simp

end Slotted
