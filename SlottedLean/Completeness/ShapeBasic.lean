module

public import SlottedLean.Completeness.Eq

@[expose] public section

/-! Basic facts about shapes: `Node.cmp` is a linear order, and weak shapes commute with injective renamings. -/

namespace Slotted

/-! ## Linear orders given by comparison functions -/

structure LinCmp {α: Type} (cmp: α → α → Ordering) : Prop where
  swap : ∀ a b, cmp b a = (cmp a b).swap
  trans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt
  eq : ∀ a b, cmp a b = .eq → a = b

theorem LinCmp.of_ord {α: Type} [Ord α] [Std.OrientedOrd α] [Std.TransOrd α] [Std.LawfulEqOrd α] :
    LinCmp (compare : α → α → Ordering) :=
  ⟨fun _ _ => Std.OrientedCmp.eq_swap, fun _ _ _ => Std.TransCmp.lt_trans,
   fun _ _ => Std.LawfulEqCmp.eq_of_compare⟩

theorem LinCmp.refl {α: Type} {cmp: α → α → Ordering} (h: LinCmp cmp) (a: α) : cmp a a = .eq := by
  have := h.swap a a
  cases e : cmp a a <;> simp_all

-- lexicographic combination of two comparisons.
theorem then_trans {a1 b1 a2 b2 c2: Ordering} {x y z: α} {cmp: α → α → Ordering} (h: LinCmp cmp)
    (e1: cmp x y = a1) (e2: cmp y z = b1)
    (h1: a1.then a2 = .lt) (h2: b1.then b2 = .lt) (hc: a1 = .eq → b1 = .eq → a2 = .lt → b2 = .lt → c2 = .lt) :
    (cmp x z).then c2 = .lt := by
  rw [Ordering.then_eq_lt] at h1 h2 ⊢
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h.trans _ _ _ (e1 ▸ h1) (e2 ▸ h2))
  · have := h.eq _ _ (e2 ▸ h2); subst this; exact Or.inl (e1 ▸ h1)
  · have := h.eq _ _ (e1 ▸ h1); subst this; exact Or.inl (e2 ▸ h2)
  · have := h.eq _ _ (e1 ▸ h1); subst this
    have := h.eq _ _ (e2 ▸ h2); subst this
    exact Or.inr ⟨h.refl _, hc h1 h2 h1' h2'⟩

theorem cmp_list_lin {α: Type} {cmp: α → α → Ordering} (h: LinCmp cmp) : LinCmp (cmp_list cmp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    induction a generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys => simp only [cmp_list, Ordering.swap_then, ← h.swap x y, ih ys]
  · intro a b c
    induction a generalizing b c with
    | nil => cases b <;> cases c <;> simp [cmp_list]
    | cons x xs ih =>
      cases b with
      | nil => simp [cmp_list]
      | cons y ys =>
        cases c with
        | nil => simp [cmp_list]
        | cons z zs =>
          simp only [cmp_list]
          intro h1 h2
          exact then_trans h rfl rfl h1 h2 (fun _ _ h1' h2' => ih ys zs h1' h2')
  · intro a b
    induction a generalizing b with
    | nil => cases b <;> simp [cmp_list]
    | cons x xs ih =>
      cases b with
      | nil => simp [cmp_list]
      | cons y ys =>
        simp only [cmp_list, Ordering.then_eq_eq]
        rintro ⟨h1, h2⟩
        rw [h.eq _ _ h1, ih ys h2]

theorem AppliedId.cmp_lin : LinCmp AppliedId.cmp := by
  have hn : LinCmp (compare : ℕ → ℕ → Ordering) := LinCmp.of_ord
  have hl := cmp_list_lin hn
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp only [AppliedId.cmp, Ordering.swap_then, ← hn.swap a.id b.id, ← hl.swap a.args b.args]
  · intro a b c h1 h2
    simp only [AppliedId.cmp] at *
    exact then_trans hn rfl rfl h1 h2 (fun _ _ h1' h2' => hl.trans _ _ _ h1' h2')
  · intro a b h
    exact AppliedId.cmp_eq h

theorem Node.cmp_lin : LinCmp Node.cmp := by
  have hn : LinCmp (compare : ℕ → ℕ → Ordering) := LinCmp.of_ord
  have hs : LinCmp (compare : String → String → Ordering) := LinCmp.of_ord
  have ha := AppliedId.cmp_lin
  have hl := cmp_list_lin ha
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rcases a with a | ⟨v, x⟩ | ⟨f, xs⟩ <;> rcases b with b | ⟨w, y⟩ | ⟨g, ys⟩ <;>
      simp only [Node.cmp, Ordering.swap_then] <;>
      first | rfl | exact hn.swap _ _ | rw [hn.swap v w, ha.swap x y] | rw [hs.swap f g, hl.swap xs ys]
  · intro a b c h1 h2
    cases a <;> cases b <;> cases c <;> simp only [Node.cmp] at h1 h2 ⊢ <;> try simp_all
    · exact hn.trans _ _ _ h1 h2
    · exact then_trans hn rfl rfl h1 h2 (fun _ _ h1' h2' => ha.trans _ _ _ h1' h2')
    · exact then_trans hs rfl rfl h1 h2 (fun _ _ h1' h2' => hl.trans _ _ _ h1' h2')
  · intro a b h
    exact Node.cmp_eq h

/-! ## Minima -/

-- The fold computing the strong shape yields a minimum.
theorem foldl_min_le (L: List (Node × List Slot)) (init: Node) :
    let r := L.foldl (fun best s => if s.1.cmp best == .lt then s.1 else best) init
    init.cmp r ≠ .lt ∧ ∀ s ∈ L, s.1.cmp r ≠ .lt := by
  induction L generalizing init with
  | nil => simp [Node.cmp_lin.refl]
  | cons s L ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    by_cases hc : (s.1.cmp init == .lt) = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih s.1
      refine ⟨fun h => h1 (Node.cmp_lin.trans _ _ _ (beq_iff_eq.mp hc) h |> fun h' => ?_), h1, h2⟩
      -- `s < init < r` contradicts `¬ s < r`.
      exact absurd (Node.cmp_lin.trans _ _ _ (beq_iff_eq.mp hc) h) h1
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨h1, h2⟩ := ih init
      refine ⟨h1, ?_, h2⟩
      intro h
      -- `s < r` and `¬ init < r`: then `s < init`, as `r ≤ init`.
      apply hc
      apply beq_iff_eq.mpr
      have hr : (L.foldl (fun best s => if s.1.cmp best == .lt then s.1 else best) init).cmp init ≠ .gt := by
        rw [Node.cmp_lin.swap]; intro e; apply h1; cases e' : init.cmp _ <;> simp_all
      cases e : (L.foldl (fun best s => if s.1.cmp best == .lt then s.1 else best) init).cmp init
      · exact Node.cmp_lin.trans _ _ _ h e
      · rw [← Node.cmp_lin.eq _ _ e]; exact h
      · exact absurd e hr

-- Two minima of the same set are equal.
theorem min_unique {a b: Node} (ha: b.cmp a ≠ .lt) (hb: a.cmp b ≠ .lt) : a = b := by
  apply Node.cmp_lin.eq
  have := Node.cmp_lin.swap a b
  cases e : a.cmp b <;> simp_all

/-! ## Weak shapes commute with injective renamings -/

section
variable {f: Slot → Slot} {D: Slot → Prop} (hf: ∀ a b, D a → D b → f a = f b → a = b)
include hf

theorem idxOf?_map_inj {s: Slot} : (seen: List Slot) → D s → (∀ t ∈ seen, D t) →
    (seen.map f).idxOf? (f s) = seen.idxOf? s
  | [], _, _ => rfl
  | t :: seen, hs, hseen => by
    have ih := idxOf?_map_inj seen hs (fun u hu => hseen u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons, List.idxOf?_cons, ih]
    by_cases h : t = s
    · subst h; simp
    · have : f t ≠ f s := fun e => h (hf _ _ (hseen t List.mem_cons_self) hs e)
      simp [h, this, beq_iff_eq]

theorem weak_shape_slot_map {s: Slot} {seen: List Slot} (hs: D s) (hseen: ∀ t ∈ seen, D t) :
    weak_shape_slot (f s) (seen.map f) = ((weak_shape_slot s seen).1, (weak_shape_slot s seen).2.map f) := by
  unfold weak_shape_slot
  rw [idxOf?_map_inj hf seen hs hseen]
  split <;> simp

omit hf in
theorem weak_shape_slot_dom {s: Slot} {seen: List Slot} (hs: D s) (hseen: ∀ t ∈ seen, D t) :
    ∀ t ∈ (weak_shape_slot s seen).2, D t := by
  unfold weak_shape_slot
  split
  · exact hseen
  · intro t ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hseen t ht
    · exact hs

theorem weak_shape_args_fold_map : (L A S: List Slot) → (∀ t ∈ L, D t) → (∀ t ∈ S, D t) →
    (L.map f).foldl (fun (args, seen) s => let (s, seen) := weak_shape_slot s seen; (args ++ [s], seen)) (A, S.map f) =
      ((L.foldl (fun (args, seen) s => let (s, seen) := weak_shape_slot s seen; (args ++ [s], seen)) (A, S)).1,
       (L.foldl (fun (args, seen) s => let (s, seen) := weak_shape_slot s seen; (args ++ [s], seen)) (A, S)).2.map f) ∧
    ∀ t ∈ (L.foldl (fun (args, seen) s => let (s, seen) := weak_shape_slot s seen; (args ++ [s], seen)) (A, S)).2, D t
  | [], A, S, _, hS => ⟨rfl, hS⟩
  | s :: L, A, S, hL, hS => by
    have hs := hL s List.mem_cons_self
    have := weak_shape_args_fold_map L (A ++ [(weak_shape_slot s S).1]) (weak_shape_slot s S).2
      (fun t ht => hL t (List.mem_cons_of_mem _ ht)) (weak_shape_slot_dom hs hS)
    simp only [List.map_cons, List.foldl_cons, weak_shape_slot_map hf hs hS]
    exact this

theorem weak_shape_applied_id_map {x: AppliedId} {seen: List Slot} (hx: ∀ t ∈ x.args, D t) (hseen: ∀ t ∈ seen, D t) :
    weak_shape_applied_id (x.map_slots f) (seen.map f) =
      ((weak_shape_applied_id x seen).1, (weak_shape_applied_id x seen).2.map f) ∧
    ∀ t ∈ (weak_shape_applied_id x seen).2, D t := by
  have := weak_shape_args_fold_map hf x.args [] seen hx hseen
  simp only [weak_shape_applied_id, AppliedId.map_slots]
  exact ⟨by rw [this.1], this.2⟩

theorem weak_shape_app_fold_map : (L ys: List AppliedId) → (S: List Slot) → (∀ x ∈ L, ∀ t ∈ x.args, D t) →
    (∀ t ∈ S, D t) →
    (L.map (·.map_slots f)).foldl (fun (xs, seen) x => let (x, seen) := weak_shape_applied_id x seen; (xs ++ [x], seen))
      (ys, S.map f) =
      ((L.foldl (fun (xs, seen) x => let (x, seen) := weak_shape_applied_id x seen; (xs ++ [x], seen)) (ys, S)).1,
       (L.foldl (fun (xs, seen) x => let (x, seen) := weak_shape_applied_id x seen; (xs ++ [x], seen)) (ys, S)).2.map f)
  | [], ys, S, _, _ => rfl
  | x :: L, ys, S, hL, hS => by
    have hx := hL x List.mem_cons_self
    obtain ⟨e, hd⟩ := weak_shape_applied_id_map hf hx hS
    simp only [List.map_cons, List.foldl_cons, e]
    exact weak_shape_app_fold_map L _ _ (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hd

theorem weak_shape_map {n: Node} (hn: ∀ t ∈ n.slots, D t) :
    weak_shape (n.map_slots f) = ((weak_shape n).1, (weak_shape n).2.map f) := by
  cases n with
  | Var s => simp [weak_shape, Node.map_slots]
  | Bind v x =>
    have hv : D v := hn v (by simp [Node.slots])
    have hx : ∀ t ∈ x.args, D t := fun t ht => hn t (by simp [Node.slots, ht])
    have := (weak_shape_applied_id_map hf (seen := [v]) hx (by simpa using hv)).1
    simp only [List.map_cons, List.map_nil] at this
    simp only [weak_shape, Node.map_slots, this]
  | App g xs =>
    have := weak_shape_app_fold_map hf xs [] [] (fun x hx t ht => hn t (by
      simp only [Node.slots, List.mem_flatMap]; exact ⟨x, hx, ht⟩)) (by simp)
    simp only [List.map_nil] at this
    simp only [weak_shape, Node.map_slots, this]

end

end Slotted
