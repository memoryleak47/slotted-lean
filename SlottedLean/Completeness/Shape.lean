module

public import SlottedLean.Completeness.ShapeBasic

@[expose] public section

/-! Variants and strong shapes.

* The variants of an e-node form an equivalence class (as groups are closed under composition and inverses).
* The strong shape only depends on this class.
* The strong shape commutes with injective renamings.
-/

namespace Slotted

variable {eg: SlottedEGraph}

/-! ## Variants of applied-ids -/

-- `y` is a variant of `x`.
def CV (eg: SlottedEGraph) (x y: AppliedId) : Prop := y.id = x.id ∧ GVariant (eg.cls x.id).group y.args x.args

theorem mem_applied_id_variants_iff {x y: AppliedId} : y ∈ eg.uf.applied_id_variants x ↔ CV eg x y := by
  rw [mem_applied_id_variants]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨rfl, p, hp, rfl⟩
  · rintro ⟨h1, p, hp, h2⟩; exact ⟨p, hp, by cases y; simp_all⟩

theorem CV.refl (hwf: WF eg) {x: AppliedId} (hx: Valid eg x) : CV eg x x :=
  ⟨rfl, GVariant.refl (hwf.group_id _ hx.1) hx.2.2⟩

theorem CV.symm (hwf: WF eg) {x y: AppliedId} (hx: Valid eg x) (h: CV eg x y) : CV eg y x := by
  obtain ⟨hid, hv⟩ := h
  refine ⟨hid.symm, ?_⟩
  rw [hid]
  exact hv.symm (hwf.group_perm _ hx.1) (hwf.group_id _ hx.1) (hwf.group_closed _ hx.1) hx.2.2

theorem CV.trans (hwf: WF eg) {x y z: AppliedId} (hx: Valid eg x) (h1: CV eg x y) (h2: CV eg y z) : CV eg x z := by
  obtain ⟨hid1, hv1⟩ := h1
  obtain ⟨hid2, hv2⟩ := h2
  refine ⟨hid2.trans hid1, ?_⟩
  rw [hid1] at hv2
  exact hv2.trans (hwf.group_perm _ hx.1) (hwf.group_closed _ hx.1) hv1

theorem CV.valid (hwf: WF eg) {x y: AppliedId} (hx: Valid eg x) (h: CV eg x y) : Valid eg y :=
  valid_applied_variant hwf hx (mem_applied_id_variants_iff.mpr h)

theorem GVariant.args_sub {g: PermGroup} {n: ℕ} (hperm: ∀ p ∈ g.perms, IsPerm n p) {a b: List Slot}
    (hb: b.length = n) (h: GVariant g a b) : ∀ s ∈ a, s ∈ b := by
  obtain ⟨p, hp, rfl⟩ := h
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
  have : j < b.length := hb ▸ (hperm p hp).lt hj
  simp [List.getElem?_eq_getElem this, List.getElem_mem]

theorem CV.args_sub (hwf: WF eg) {x y: AppliedId} (hx: Valid eg x) (h: CV eg x y) : ∀ s ∈ y.args, s ∈ x.args :=
  h.2.args_sub (hwf.group_perm _ hx.1) hx.2.2

/-! ## Variants of e-nodes -/

-- `v` is a variant of `n`.
def NV (eg: SlottedEGraph) : Node → Node → Prop
  | .Var s, .Var t => s = t
  | .Bind w x, .Bind w' y => w = w' ∧ CV eg x y
  | .App f xs, .App g ys => f = g ∧ List.Forall₂ (CV eg) xs ys
  | _, _ => False

theorem mem_node_variants_iff {n v: Node} : v ∈ node_variants eg.uf n ↔ NV eg n v := by
  cases n with
  | Var s => cases v <;> simp [node_variants, NV, eq_comm]
  | Bind w x =>
    cases v <;> simp [node_variants, NV, mem_applied_id_variants_iff, eq_comm, and_comm]
  | App f xs =>
    cases v with
    | App g ys =>
      simp only [node_variants, List.mem_map, NV, Node.App.injEq]
      constructor
      · rintro ⟨zs, hzs, rfl, rfl⟩
        exact ⟨rfl, ((mem_foldr_product _ xs zs).mp hzs).imp (fun _ _ h => mem_applied_id_variants_iff.mp h)⟩
      · rintro ⟨rfl, h⟩
        exact ⟨ys, (mem_foldr_product _ xs ys).mpr (h.imp (fun _ _ h => mem_applied_id_variants_iff.mpr h)), rfl, rfl⟩
    | _ => simp [node_variants, NV]

theorem forall₂_refl' {R: α → α → Prop} : (l: List α) → (∀ a ∈ l, R a a) → List.Forall₂ R l l
  | [], _ => List.Forall₂.nil
  | a :: l, h => List.Forall₂.cons (h a List.mem_cons_self) (forall₂_refl' l (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem forall₂_symm' {R S: α → α → Prop} : {l l': List α} → (∀ a ∈ l, ∀ b, R a b → S b a) →
    List.Forall₂ R l l' → List.Forall₂ S l' l
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, _ :: _, h, .cons h1 h2 =>
    List.Forall₂.cons (h _ List.mem_cons_self _ h1) (forall₂_symm' (fun a ha => h a (List.mem_cons_of_mem _ ha)) h2)

theorem forall₂_trans' {R S T: α → α → Prop} : {l1 l2 l3: List α} → (∀ a ∈ l1, ∀ b c, R a b → S b c → T a c) →
    List.Forall₂ R l1 l2 → List.Forall₂ S l2 l3 → List.Forall₂ T l1 l3
  | [], [], [], _, _, _ => List.Forall₂.nil
  | _ :: _, _ :: _, _ :: _, h, .cons h1 h2, .cons h3 h4 =>
    List.Forall₂.cons (h _ List.mem_cons_self _ _ h1 h3)
      (forall₂_trans' (fun a ha => h a (List.mem_cons_of_mem _ ha)) h2 h4)

theorem forall₂_mem_left {R: α → β → Prop} {xs: List α} {ys: List β} (h: List.Forall₂ R xs ys) {x: α}
    (hx: x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at hx
  | cons h1 _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨y, hy, h⟩ := ih hx; exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem forall₂_imp_mem {R S: α → β → Prop} : {xs: List α} → {ys: List β} →
    (∀ x ∈ xs, ∀ y ∈ ys, R x y → S x y) → List.Forall₂ R xs ys → List.Forall₂ S xs ys
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, _ :: _, h, .cons h1 h2 =>
    List.Forall₂.cons (h _ List.mem_cons_self _ List.mem_cons_self h1)
      (forall₂_imp_mem (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h2)

theorem NV.refl (hwf: WF eg) {n: Node} (hn: NodeValid eg n) : NV eg n n :=
  mem_node_variants_iff.mp (mem_node_variants_self hwf hn)

theorem NV.symm (hwf: WF eg) {n v: Node} (hn: NodeValid eg n) (h: NV eg n v) : NV eg v n := by
  cases n <;> cases v <;> simp only [NV] at h ⊢
  · exact h.symm
  · exact ⟨h.1.symm, h.2.symm hwf (hn _ (by simp [Node.children]))⟩
  · exact ⟨h.1.symm, forall₂_symm' (fun a ha b h => h.symm hwf (hn a (by simpa [Node.children] using ha))) h.2⟩

theorem NV.trans (hwf: WF eg) {n v w: Node} (hn: NodeValid eg n) (h1: NV eg n v) (h2: NV eg v w) : NV eg n w := by
  cases n <;> cases v <;> cases w <;> simp only [NV] at h1 h2 ⊢
  · exact h1.trans h2
  · exact ⟨h1.1.trans h2.1, h1.2.trans hwf (hn _ (by simp [Node.children])) h2.2⟩
  · exact ⟨h1.1.trans h2.1, forall₂_trans' (fun a ha b c h h' =>
      h.trans hwf (hn a (by simpa [Node.children] using ha)) h') h1.2 h2.2⟩

theorem NV.valid (hwf: WF eg) {n v: Node} (hn: NodeValid eg n) (h: NV eg n v) : NodeValid eg v :=
  valid_variant hwf hn (mem_node_variants_iff.mpr h)

-- variants of each other have the same variants.
theorem NV.variants_eq (hwf: WF eg) {n v: Node} (hn: NodeValid eg n) (h: NV eg n v) (w: Node) :
    w ∈ node_variants eg.uf n ↔ w ∈ node_variants eg.uf v := by
  simp only [mem_node_variants_iff]
  exact ⟨fun h' => (h.symm hwf hn).trans hwf (h.valid hwf hn) h', fun h' => h.trans hwf hn h'⟩

theorem NV.bound_slots {n v: Node} (h: NV eg n v) : v.bound_slots = n.bound_slots := by
  cases n <;> cases v <;> simp_all [NV, Node.bound_slots]

-- variants only use slots of the original e-node.
theorem NV.slots_sub (hwf: WF eg) {n v: Node} (hn: NodeValid eg n) (h: NV eg n v) : ∀ s ∈ v.slots, s ∈ n.slots := by
  cases n <;> cases v <;> simp only [NV] at h
  · simp [Node.slots, h]
  · intro s hs
    simp only [Node.slots, List.mem_cons] at hs ⊢
    rcases hs with rfl | hs
    · exact Or.inl h.1.symm
    · exact Or.inr (h.2.args_sub hwf (hn _ (by simp [Node.children])) s hs)
  · intro s hs
    simp only [Node.slots, List.mem_flatMap] at hs ⊢
    obtain ⟨y, hy, hs⟩ := hs
    obtain ⟨x, hx, hxy⟩ := forall₂_mem_right h.2 hy
    exact ⟨x, hx, hxy.args_sub hwf (hn x (by simpa [Node.children] using hx)) s hs⟩

/-! ## Canonical e-nodes -/

-- All children of `n` are canonical.
def NodeCanon (eg: SlottedEGraph) (n: Node) : Prop := ∀ c ∈ n.children, eg.is_leader c.id

theorem find_of_leader {x: AppliedId} (h: eg.is_leader x.id) : eg.uf.find x = x := find_self h.symm

theorem canon_canon_node (hwf: WF eg) {n: Node} (hn: NodeValid eg n) : NodeCanon eg (canon_node eg n) := by
  intro c hc
  cases n with
  | Var s => simp [canon_node, Node.children] at hc
  | Bind v x =>
    simp only [canon_node, Node.children, List.mem_singleton] at hc
    subst hc; exact find_leader hwf _ (hn _ (by simp [Node.children]))
  | App f xs =>
    simp only [canon_node, Node.children, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc; exact find_leader hwf _ (hn x (by simpa [Node.children] using hx))

theorem canon_node_of_canon {n: Node} (h: NodeCanon eg n) : canon_node eg n = n := by
  cases n with
  | Var s => rfl
  | Bind v x => simp [canon_node, find_of_leader (h x (by simp [Node.children]))]
  | App f xs =>
    simp only [canon_node, Node.App.injEq, true_and]
    conv => rhs; rw [← List.map_id xs]
    exact List.map_congr_left (fun x hx => find_of_leader (h x (by simpa [Node.children] using hx)))

theorem NV.canon {n v: Node} (hn: NodeCanon eg n) (h: NV eg n v) : NodeCanon eg v := by
  intro c hc
  cases n <;> cases v <;> simp only [NV] at h
  case Var.Var => simp [Node.children] at hc
  case Bind.Bind =>
    simp only [Node.children, List.mem_singleton] at hc
    subst hc; rw [h.2.1]; exact hn _ (by simp [Node.children])
  case App.App =>
    simp only [Node.children] at hc
    obtain ⟨x, hx, hxc⟩ := forall₂_mem_right h.2 hc
    rw [hxc.1]; exact hn x (by simpa [Node.children] using hx)

theorem Node.children_map_slots (f: Slot → Slot) (n: Node) :
    (n.map_slots f).children = n.children.map (·.map_slots f) := by
  cases n <;> simp [Node.map_slots, Node.children]

theorem NodeCanon.map_slots {n: Node} (f: Slot → Slot) (h: NodeCanon eg n) : NodeCanon eg (n.map_slots f) := by
  intro c hc
  rw [Node.children_map_slots] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact h c' hc'

theorem NodeCanon.of_map_slots {n: Node} {f: Slot → Slot} (h: NodeCanon eg (n.map_slots f)) : NodeCanon eg n := by
  intro c hc
  exact h (c.map_slots f) (by rw [Node.children_map_slots]; exact List.mem_map_of_mem hc)

/-! ## `NodeEQ` -/

theorem NodeEQ.symm (hwf: WF eg) {n m: Node} (h: NodeEQ eg n m) : NodeEQ eg m n := by
  cases n <;> cases m <;> simp only [NodeEQ] at h ⊢
  · exact h.symm
  · exact ⟨h.1.symm, h.2.symm hwf⟩
  · exact ⟨h.1.symm, forall₂_symm' (fun _ _ _ h => h.symm hwf) h.2⟩

theorem NodeEQ.trans (hwf: WF eg) {n m k: Node} (h1: NodeEQ eg n m) (h2: NodeEQ eg m k) : NodeEQ eg n k := by
  cases n <;> cases m <;> cases k <;> simp only [NodeEQ] at h1 h2 ⊢
  · exact h1.trans h2
  · exact ⟨h1.1.trans h2.1, h1.2.trans hwf h2.2⟩
  · exact ⟨h1.1.trans h2.1, forall₂_trans' (fun _ _ _ _ h h' => h.trans hwf h') h1.2 h2.2⟩

theorem NodeEQ.refl (hwf: WF eg) {n: Node} (hn: NodeValid eg n) : NodeEQ eg n n := by
  cases n with
  | Var s => rfl
  | Bind v x => exact ⟨rfl, EQ.refl hwf (hn x (by simp [Node.children]))⟩
  | App f xs => exact ⟨rfl, forall₂_refl' xs (fun x hx => EQ.refl hwf (hn x (by simpa [Node.children] using hx)))⟩

theorem NodeEQ.valid_left {n m: Node} (h: NodeEQ eg n m) : NodeValid eg n := by
  intro c hc
  cases n <;> cases m <;> simp only [NodeEQ] at h
  case Var.Var => simp [Node.children] at hc
  case Bind.Bind =>
    simp only [Node.children, List.mem_singleton] at hc
    subst hc; exact h.2.1
  case App.App =>
    simp only [Node.children] at hc
    obtain ⟨y, -, hy⟩ := forall₂_mem_left h.2 hc; exact hy.1

theorem NodeEQ.valid_right {n m: Node} (h: NodeEQ eg n m) : NodeValid eg m := by
  intro c hc
  cases n <;> cases m <;> simp only [NodeEQ] at h
  case Var.Var => simp [Node.children] at hc
  case Bind.Bind =>
    simp only [Node.children, List.mem_singleton] at hc
    subst hc; exact h.2.2.1
  case App.App =>
    simp only [Node.children] at hc
    obtain ⟨y, -, hy⟩ := forall₂_mem_right h.2 hc; exact hy.2.1

theorem NodeEQ.canon (hwf: WF eg) {n: Node} (hn: NodeValid eg n) : NodeEQ eg n (canon_node eg n) := by
  cases n with
  | Var s => rfl
  | Bind v x => exact ⟨rfl, EQ.find hwf (hn x (by simp [Node.children]))⟩
  | App f xs =>
    refine ⟨rfl, ?_⟩
    have : ∀ x ∈ xs, EQ eg x (eg.uf.find x) := fun x hx => EQ.find hwf (hn x (by simpa [Node.children] using hx))
    clear hn
    induction xs with
    | nil => exact List.Forall₂.nil
    | cons x xs ih =>
      exact List.Forall₂.cons (this x List.mem_cons_self) (ih (fun y hy => this y (List.mem_cons_of_mem _ hy)))

-- Variants are equal.
theorem NodeEQ.of_NV (hwf: WF eg) {n v: Node} (hn: NodeValid eg n) (hc: NodeCanon eg n) (h: NV eg n v) :
    NodeEQ eg n v := by
  have hv := h.valid hwf hn
  have hcv := h.canon hc
  have key : ∀ x y, x ∈ n.children → y ∈ v.children → CV eg x y → EQ eg x y := by
    intro x y hx hy hxy
    have vx := hn x hx
    have vy := hv y hy
    refine (EQ.canon_iff hwf vx vy (find_of_leader (hc x hx)) (find_of_leader (hcv y hy))).mpr
      ⟨hxy.1.symm, (hxy.symm hwf vx).2 |> fun h => hxy.1 ▸ h⟩
  cases n <;> cases v <;> simp only [NV, NodeEQ] at h ⊢
  · exact h
  · exact ⟨h.1, key _ _ (by simp [Node.children]) (by simp [Node.children]) h.2⟩
  · refine ⟨h.1, ?_⟩
    exact forall₂_imp_mem (fun x hx y hy h' => key x y (by simpa [Node.children] using hx)
      (by simpa [Node.children] using hy) h') h.2

-- Equal canonical e-nodes are variants.
theorem NV.of_NodeEQ (hwf: WF eg) {n v: Node} (hcn: NodeCanon eg n) (hcv: NodeCanon eg v) (h: NodeEQ eg n v) :
    NV eg n v := by
  have hn := h.valid_left
  have key : ∀ x y, x ∈ n.children → y ∈ v.children → EQ eg x y → CV eg x y := by
    intro x y hx hy hxy
    have vx := hn x hx
    have vy := h.valid_right y hy
    obtain ⟨hid, hg⟩ := (EQ.canon_iff hwf vx vy (find_of_leader (hcn x hx)) (find_of_leader (hcv y hy))).mp hxy
    refine CV.symm hwf vy ⟨hid, hid ▸ hg⟩
  cases n <;> cases v <;> simp only [NV, NodeEQ] at h ⊢
  · exact h
  · exact ⟨h.1, key _ _ (by simp [Node.children]) (by simp [Node.children]) h.2⟩
  · refine ⟨h.1, ?_⟩
    exact forall₂_imp_mem (fun x hx y hy h' => key x y (by simpa [Node.children] using hx)
      (by simpa [Node.children] using hy) h') h.2

/-! ## Strong shapes only depend on the variants -/

theorem mem_strong_shape_all_iff {uf: UnionFind} {n: Node} {sl: List Slot} :
    sl ∈ (strong_shape_all uf n).2 ↔ ∃ v ∈ node_variants uf n, weak_shape v = ((strong_shape_all uf n).1, sl) := by
  constructor
  · exact mem_strong_shape_all
  · rintro ⟨v, hv, hw⟩
    have hmem : weak_shape v ∈ ((node_variants uf n).map weak_shape).filter
        (·.1.cmp (strong_shape_all uf n).1 == .eq) :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem hv, by rw [hw]; exact beq_iff_eq.mpr (Node.cmp_self _)⟩
    have := List.mem_map_of_mem (f := (·.2)) hmem
    rw [hw] at this
    exact this

-- The strong shape is the minimal weak shape of all variants.
theorem strong_shape_min {uf: UnionFind} {n: Node} (hself: n ∈ node_variants uf n) :
    (∃ v ∈ node_variants uf n, (weak_shape v).1 = (strong_shape_all uf n).1) ∧
    ∀ v ∈ node_variants uf n, (weak_shape v).1.cmp (strong_shape_all uf n).1 ≠ .lt := by
  constructor
  · have hbest := foldl_min_mem ((node_variants uf n).map weak_shape) (weak_shape n).1
    simp only [List.mem_cons, List.map_map, List.mem_map, Function.comp] at hbest
    rcases hbest with h | ⟨v, hv, h⟩
    · exact ⟨n, hself, h.symm⟩
    · exact ⟨v, hv, h⟩
  · intro v hv
    exact (foldl_min_le ((node_variants uf n).map weak_shape) (weak_shape n).1).2 _ (List.mem_map_of_mem hv)

theorem strong_shape_eq_of_variants {uf: UnionFind} {n m: Node} (hn: n ∈ node_variants uf n)
    (hm: m ∈ node_variants uf m) (h: ∀ w, w ∈ node_variants uf n ↔ w ∈ node_variants uf m) :
    (strong_shape_all uf n).1 = (strong_shape_all uf m).1 ∧
    ∀ sl, sl ∈ (strong_shape_all uf n).2 ↔ sl ∈ (strong_shape_all uf m).2 := by
  obtain ⟨⟨v, hv, hvb⟩, hmin⟩ := strong_shape_min hn
  obtain ⟨⟨w, hw, hwb⟩, hmin'⟩ := strong_shape_min hm
  have e : (strong_shape_all uf n).1 = (strong_shape_all uf m).1 :=
    min_unique (hwb ▸ hmin w ((h w).mpr hw)) (hvb ▸ hmin' v ((h v).mp hv))
  refine ⟨e, fun sl => ?_⟩
  simp only [mem_strong_shape_all_iff, e, h]

-- Variants have the same strong shape.
theorem NV.strong_shape (hwf: WF eg) {n v: Node} (hn: NodeValid eg n) (h: NV eg n v) :
    (strong_shape_all eg.uf v).1 = (strong_shape_all eg.uf n).1 ∧
    ∀ sl, sl ∈ (strong_shape_all eg.uf v).2 ↔ sl ∈ (strong_shape_all eg.uf n).2 :=
  strong_shape_eq_of_variants (mem_node_variants_self hwf (h.valid hwf hn)) (mem_node_variants_self hwf hn)
    (fun w => (h.variants_eq hwf hn w).symm)

/-! ## Strong shapes commute with injective renamings -/

theorem applied_id_variants_map (hwf: WF eg) (f: Slot → Slot) {x: AppliedId} (hx: Valid eg x) :
    eg.uf.applied_id_variants (x.map_slots f) = (eg.uf.applied_id_variants x).map (·.map_slots f) := by
  simp only [UnionFind.applied_id_variants, AppliedId.map_slots, List.map_map]
  apply List.map_congr_left
  intro p hp
  have hp' : IsPerm (eg.arity x.id) p := hwf.group_perm _ hx.1 p (Std.HashSet.mem_toList.mp hp)
  simp only [Function.comp, AppliedId.mk.injEq, true_and, List.map_map]
  apply List.map_congr_left
  intro j hj
  have : j < x.args.length := hx.2.2 ▸ hp'.lt hj
  simp [List.getElem?_eq_getElem this]

theorem foldr_product_map (V: AppliedId → List AppliedId) (g: AppliedId → AppliedId) :
    (xs: List AppliedId) → (∀ x ∈ xs, V (g x) = (V x).map g) →
    (xs.map g).foldr (fun x acc => (V x).flatMap (fun x' => acc.map (x' :: ·))) [[]] =
      (xs.foldr (fun x acc => (V x).flatMap (fun x' => acc.map (x' :: ·))) [[]]).map (·.map g)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.foldr_cons, h x List.mem_cons_self,
      foldr_product_map V g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [List.flatMap_map, List.map_flatMap, Function.comp_def]

theorem node_variants_map (hwf: WF eg) (f: Slot → Slot) {n: Node} (hn: NodeValid eg n) :
    node_variants eg.uf (n.map_slots f) = (node_variants eg.uf n).map (·.map_slots f) := by
  cases n with
  | Var s => simp [node_variants, Node.map_slots]
  | Bind v x =>
    simp only [node_variants, Node.map_slots, applied_id_variants_map hwf f (hn x (by simp [Node.children])),
      List.map_map]
    rfl
  | App g xs =>
    simp only [node_variants, Node.map_slots]
    rw [foldr_product_map _ _ xs (fun x hx => applied_id_variants_map hwf f (hn x (by simpa [Node.children] using hx)))]
    simp [List.map_map, Function.comp]

theorem foldl_best_map (g: List Slot → List Slot) : (L: List (Node × List Slot)) → (init: Node) →
    (L.map (fun p => (p.1, g p.2))).foldl (fun best s => if s.1.cmp best == .lt then s.1 else best) init =
      L.foldl (fun best s => if s.1.cmp best == .lt then s.1 else best) init
  | [], _ => rfl
  | p :: L, init => by simp only [List.map_cons, List.foldl_cons]; exact foldl_best_map g L _

theorem strong_shape_map (hwf: WF eg) {f: Slot → Slot} {n: Node} (hn: NodeValid eg n)
    (hf: ∀ a b, a ∈ n.slots → b ∈ n.slots → f a = f b → a = b) :
    strong_shape_all eg.uf (n.map_slots f) =
      ((strong_shape_all eg.uf n).1, (strong_shape_all eg.uf n).2.map (·.map f)) := by
  have hws : ∀ v ∈ node_variants eg.uf n, weak_shape (v.map_slots f) = ((weak_shape v).1, (weak_shape v).2.map f) :=
    fun v hv => weak_shape_map hf (NV.slots_sub hwf hn (mem_node_variants_iff.mp hv))
  have hshapes : (node_variants eg.uf (n.map_slots f)).map weak_shape =
      ((node_variants eg.uf n).map weak_shape).map (fun p => (p.1, p.2.map f)) := by
    rw [node_variants_map hwf f hn, List.map_map, List.map_map]
    exact List.map_congr_left (fun v hv => hws v hv)
  have hinit : (weak_shape (n.map_slots f)).1 = (weak_shape n).1 := by
    rw [weak_shape_map hf (fun t ht => ht)]
  unfold strong_shape_all
  simp only [hshapes, hinit, foldl_best_map]
  rw [List.filter_map, List.map_map, List.map_map]
  rfl

/-! ## Weak shapes of weak shapes -/

theorem map_eq_self_iff' {f: α → α} : (l: List α) → l.map f = l → ∀ a ∈ l, f a = a
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact map_eq_self_iff' l h.2 b hb

theorem getD_inj_lt {sl: List Slot} (hsl: sl.Nodup) :
    ∀ a b, a < sl.length → b < sl.length → sl.getD a 0 = sl.getD b 0 → a = b := by
  intro a b ha hb h
  simp only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h
  exact (hsl.getElem_inj_iff).mp h

-- The weak shape of a weak shape is itself, with the identity slots.
theorem weak_shape_idem (v: Node) :
    weak_shape (weak_shape v).1 = ((weak_shape v).1, List.range (weak_shape v).2.length) := by
  obtain ⟨hnd, hlt, hspec⟩ := weak_shape_spec v
  set sh := (weak_shape v).1
  set sl := (weak_shape v).2
  have e := weak_shape_map (f := (sl.getD · 0)) (D := (· < sl.length)) (getD_inj_lt hnd) (n := sh) hlt
  rw [hspec] at e
  -- `e : weak_shape v = ((weak_shape sh).1, (weak_shape sh).2.map (sl.getD · 0))`
  have e1 : (weak_shape sh).1 = sh := by
    have := congrArg Prod.fst e; exact this.symm
  have e2 : sl = (weak_shape sh).2.map (sl.getD · 0) := congrArg Prod.snd e
  obtain ⟨-, -, hspec'⟩ := weak_shape_spec sh
  rw [e1] at hspec'
  have hfix : ∀ i ∈ sh.slots, (weak_shape sh).2.getD i 0 = i := by
    have := congrArg Node.slots hspec'
    rw [slots_map_slots] at this
    exact map_eq_self_iff' _ this
  have hsurj := weak_shape_surj sh
  rw [e1] at hsurj
  have hlen : (weak_shape sh).2.length = sl.length := by
    have := congrArg List.length e2; simp at this; omega
  refine Prod.ext e1 ?_
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  have := hfix i (hsurj i h1)
  simp only [List.getD_eq_getElem _ _ h1] at this
  simpa using this

/-! ## Keys -/

-- The strong shape of a canonical e-node is a canonical e-node, which is its own strong shape.
theorem strong_shape_key (hwf: WF eg) {C: Node} (hC: NodeValid eg C) (hcC: NodeCanon eg C) {sl: List Slot}
    (hsl: sl ∈ (strong_shape_all eg.uf C).2) :
    let sh := (strong_shape_all eg.uf C).1
    NodeValid eg sh ∧ NodeCanon eg sh ∧ (strong_shape_all eg.uf sh).1 = sh ∧
    List.range sl.length ∈ (strong_shape_all eg.uf sh).2 ∧
    NV eg C (sh.map_slots (sl.getD · 0)) := by
  intro sh
  obtain ⟨v, hv, hw⟩ := mem_strong_shape_all hsl
  obtain ⟨hnd, hlt, hsurj, hshv⟩ := strong_shape_facts hwf hC hsl
  have hspec := (weak_shape_spec v).2.2
  rw [hw] at hspec
  -- `sh.map sl = v`
  have hNV : NV eg C v := mem_node_variants_iff.mp hv
  have hcv : NodeCanon eg v := hNV.canon hcC
  have hcsh : NodeCanon eg sh := by rw [← hspec] at hcv; exact hcv.of_map_slots
  have hvalid_v := hNV.valid hwf hC
  have e1 := strong_shape_map hwf hshv (f := (sl.getD · 0)) (fun a b ha hb => getD_inj_lt hnd a b (hlt a ha) (hlt b hb))
  rw [hspec] at e1
  have e2 := (hNV.strong_shape hwf hC).1
  have hfix : (strong_shape_all eg.uf sh).1 = sh := by
    have := congrArg Prod.fst e1; simp only at this; rw [← this, e2]
  refine ⟨hshv, hcsh, hfix, ?_, hspec ▸ hNV⟩
  -- `sh` is its own weak shape, with the identity slots.
  have hidem := weak_shape_idem v
  rw [hw] at hidem
  apply mem_strong_shape_all_iff.mpr
  refine ⟨sh, mem_node_variants_self hwf hshv, ?_⟩
  rw [hfix]
  exact hidem

end Slotted
