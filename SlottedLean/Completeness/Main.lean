module

public import SlottedLean.Completeness.RebuildHC

@[expose] public section

/-! Completeness of the term-level interface, assembled from the lemmas about closed e-graphs.

The idea: add all terms occurring in a proof `x ~ y` to the final e-graph `G`.
As `G` is closed, each such term `t` has a well-defined e-class `val t`,
and we show `val x = val y` by induction on the proof.
-/

namespace Slotted

variable {input: Input}

/-! ## Helpers -/

theorem Rep.eq {eg: SlottedEGraph} (hwf: WF eg) {t: Term} {a a': AppliedId} (r: Rep eg t a) (h: EQ eg a a') :
    Rep eg t a' := by
  cases t with
  | Var v => exact HCs.eq hwf r h
  | Bind v t => obtain ⟨c, hc, hn⟩ := r; exact ⟨c, hc, HCs.eq hwf hn h⟩
  | App f ts => obtain ⟨cs, hc, hn⟩ := r; exact ⟨cs, hc, HCs.eq hwf hn h⟩

theorem free_slots_sub {s: Slot} : (t: Term) → s ∈ free_slots t → s ∈ slots t
  | .Var v, h => by simpa [free_slots, slots] using h
  | .Bind v t, h => by
    simp only [free_slots, List.mem_filter] at h
    simp only [slots, Set.mem_union]
    exact Or.inr (free_slots_sub t h.1)
  | .App f ts, h => by
    simp only [free_slots, List.mem_flatMap] at h
    obtain ⟨⟨t, ht⟩, -, hs⟩ := h
    simp only [slots, Set.mem_iUnion]
    exact ⟨t, ht, free_slots_sub t hs⟩

/-! ## Adding several terms -/

def add_all (eg: SlottedEGraph) (ts: List Term) : SlottedEGraph := ts.foldl (fun eg t => (add_term eg t).1) eg

theorem add_all_facts {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) (ts: List Term) :
    Nonempty (SoundInv input (add_all eg ts)) ∧ WF (add_all eg ts) ∧ Grows eg (add_all eg ts) ∧
    (∀ t ∈ ts, ∃ a, Rep (add_all eg ts) t a) ∧
    (∀ x y, Valid eg x → Valid eg y → is_eq (add_all eg ts) x y = is_eq eg x y) ∧
    (Closed eg → Closed (add_all eg ts)) := by
  induction ts generalizing eg with
  | nil => exact ⟨⟨I⟩, hwf, Grows.refl eg, by simp, fun _ _ _ _ => rfl, id⟩
  | cons t ts ih =>
    let R := sound_add_term I hwf t
    obtain ⟨hI, hwf', hg, hr, he, hc⟩ := ih R.I' R.wf
    refine ⟨hI, hwf', (grows_add_term I hwf t).trans hg, ?_, ?_, ?_⟩
    · intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact ⟨_, (rep_add_term I hwf t').mono hg⟩
      · exact hr t' ht'
    · intro x y hx hy
      show is_eq (add_all (add_term eg t).1 ts) x y = is_eq eg x y
      rw [he x y (R.mono x hx) (R.mono y hy), is_eq_add_term I hwf t hx hy]
    · intro hC
      exact hc (closed_add_term I hC t)

/-! ## The terms of a proof -/

mutual
def Proof.terms : {x y: Term} → Proof input x y → List Term
  | _, _, .Axiom x y _ => [x, y]
  | _, _, .Refl e => [e]
  | _, _, .Sym x y p => x :: y :: p.terms
  | _, _, .Trans x _ z p q => x :: z :: (p.terms ++ q.terms)
  | _, _, .CongApp (l := l) (r := r) f ps => Term.App f l :: Term.App f r :: ps.terms
  | _, _, .CongBind v x y p => Term.Bind v x :: Term.Bind v y :: p.terms
  | _, _, .Rename x y m p => rename m x :: rename m y :: p.terms
  | _, _, .AlphaEquiv v v' b _ => [Term.Bind v b, Term.Bind v' (rename (flip v v') b)]

def ProofList.terms : {xs ys: List Term} → ProofList input xs ys → List Term
  | _, _, .nil => []
  | _, _, .cons p ps => p.terms ++ ps.terms
end

theorem Proof.mem_terms {x y: Term} (p: Proof input x y) : x ∈ p.terms ∧ y ∈ p.terms := by
  cases p <;> simp [Proof.terms]

/-! ## The induction over the proof -/

-- the e-class of `t` in `G`.
def tval (G: SlottedEGraph) (t: Term) : AppliedId := (add_term G t).2

section
variable {G: SlottedEGraph} (I: SoundInv input G) (hC: Closed G)
  (hax: ∀ u w, (u, w) ∈ input → ∃ a b, Rep G u a ∧ Rep G w b ∧ EQ G a b)


include hC in
theorem val_eq {t: Term} {a: AppliedId} (r: Rep G t a) : EQ G (tval G t) a := (add_term_of_rep hC r).2

include hC in
theorem repList_val : {ts: List Term} → {cs: List AppliedId} → RepList G ts cs →
    List.Forall₂ (fun t c => EQ G (tval G t) c) ts cs
  | [], [], _ => List.Forall₂.nil
  | _ :: _, _ :: _, ⟨h, hs⟩ => List.Forall₂.cons (val_eq hC h) (repList_val hs)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

include hC in
-- `cs ~ val ts ~ val ts' ~ cs'`
theorem forall₂_chain : {ts ts': List Term} → {cs cs': List AppliedId} →
    List.Forall₂ (fun t c => EQ G (tval G t) c) ts cs →
    List.Forall₂ (fun t t' => EQ G (tval G t) (tval G t')) ts ts' →
    List.Forall₂ (fun t c => EQ G (tval G t) c) ts' cs' →
    List.Forall₂ (EQ G) cs cs'
  | [], [], [], [], _, _, _ => List.Forall₂.nil
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons h1 h1s, .cons h2 h2s, .cons h3 h3s =>
    List.Forall₂.cons (((h1.symm hC.wf).trans hC.wf h2).trans hC.wf h3) (forall₂_chain h1s h2s h3s)

-- `complete_list` doesn't need these, but mutual theorems must share section variables.
set_option linter.unusedSectionVars false in
include I hC hax in
mutual
theorem complete_aux : {x y: Term} → (p: Proof input x y) → (∀ t ∈ p.terms, ∃ a, Rep G t a) →
    EQ G (tval G x) (tval G y)
  | _, _, .Axiom u w h, _ => by
    obtain ⟨a, b, ha, hb, hab⟩ := hax u w h
    exact ((val_eq hC ha).trans hC.wf hab).trans hC.wf ((val_eq hC hb).symm hC.wf)
  | _, _, .Refl e, hr => by
    obtain ⟨a, ha⟩ := hr e (by simp [Proof.terms])
    exact (val_eq hC ha).trans hC.wf ((val_eq hC ha).symm hC.wf)
  | _, _, .Sym _ _ p, hr =>
    (complete_aux p (fun t ht => hr t (by simp [Proof.terms, ht]))).symm hC.wf
  | _, _, .Trans _ _ _ p q, hr =>
    (complete_aux p (fun t ht => hr t (by simp [Proof.terms, ht]))).trans hC.wf
      (complete_aux q (fun t ht => hr t (by simp [Proof.terms, ht])))
  | _, _, .CongApp (l := l) (r := r) f ps, hr => by
    obtain ⟨a, ha0⟩ := hr (Term.App f l) (by simp [Proof.terms])
    obtain ⟨b, hb0⟩ := hr (Term.App f r) (by simp [Proof.terms])
    have h_ha : ∃ cs, RepList G l cs ∧ HCs G (.App f cs) a := ha0
    obtain ⟨cs, hcs, ha⟩ := h_ha
    have h_hb : ∃ cs, RepList G r cs ∧ HCs G (.App f cs) b := hb0
    obtain ⟨cs', hcs', hb⟩ := h_hb
    have IH := complete_list ps (fun t ht => hr t (by simp [Proof.terms, ht]))
    have hn : NodeEQ G (.App f cs) (.App f cs') :=
      ⟨rfl, forall₂_chain hC (repList_val hC hcs) IH (repList_val hC hcs')⟩
    have hab := HC.func hC (HC.congr hC.wf hn ha.hc) hb.hc
    exact ((val_eq hC ha0).trans hC.wf hab).trans hC.wf ((val_eq hC hb0).symm hC.wf)
  | _, _, .CongBind v x y p, hr => by
    obtain ⟨a, ha0⟩ := hr (Term.Bind v x) (by simp [Proof.terms])
    obtain ⟨b, hb0⟩ := hr (Term.Bind v y) (by simp [Proof.terms])
    have h_ha : ∃ c, Rep G x c ∧ HCs G (.Bind v c) a := ha0
    obtain ⟨c, hc, ha⟩ := h_ha
    have h_hb : ∃ c, Rep G y c ∧ HCs G (.Bind v c) b := hb0
    obtain ⟨c', hc', hb⟩ := h_hb
    have IH := complete_aux p (fun t ht => hr t (by simp [Proof.terms, ht]))
    have hn : NodeEQ G (.Bind v c) (.Bind v c') :=
      ⟨rfl, (((val_eq hC hc).symm hC.wf).trans hC.wf IH).trans hC.wf (val_eq hC hc')⟩
    have hab := HC.func hC (HC.congr hC.wf hn ha.hc) hb.hc
    exact ((val_eq hC ha0).trans hC.wf hab).trans hC.wf ((val_eq hC hb0).symm hC.wf)
  | _, _, .Rename x y m p, hr => by
    have IH := complete_aux p (fun t ht => hr t (by simp [Proof.terms, ht]))
    simp only [tval, add_term_rename I hC.wf m x, add_term_rename I hC.wf m y]
    exact IH.map_slots hC.wf m
  | _, _, .AlphaEquiv v v' b hv', hr => by
    obtain ⟨a, ha⟩ := hr (Term.Bind v b) (by simp [Proof.terms])
    have hy : Term.Bind v' (rename (flip v v') b) = rename (flip v v') (Term.Bind v b) := by
      simp [rename_bind, flip_apply]
    have hr' : tval G (Term.Bind v' (rename (flip v v') b)) = (tval G (Term.Bind v b)).map_slots (flip v v') := by
      rw [hy]; simp only [tval, add_term_rename I hC.wf]
    rw [hr']
    -- the e-class of `λv. b` uses neither `v` nor `v'`.
    have hfix : (tval G (Term.Bind v b)).map_slots (flip v v') = tval G (Term.Bind v b) := by
      simp only [tval, AppliedId.map_slots]
      congr 1
      conv => rhs; rw [← List.map_id (add_term G (Term.Bind v b)).2.args]
      apply List.map_congr_left
      intro s hs
      have hf := add_term_args hC ha s hs
      simp only [free_slots, List.mem_filter, decide_eq_true_eq] at hf
      have h1 : s ≠ v' := fun h => hv' (h ▸ free_slots_sub b hf.1)
      simp [flip_apply, hf.2, h1]
    rw [hfix]
    exact EQ.refl hC.wf (val_eq hC ha).1

theorem complete_list : {xs ys: List Term} → (ps: ProofList input xs ys) → (∀ t ∈ ps.terms, ∃ a, Rep G t a) →
    List.Forall₂ (fun t t' => EQ G (tval G t) (tval G t')) xs ys
  | _, _, .nil, _ => List.Forall₂.nil
  | _, _, .cons p ps, hr =>
    List.Forall₂.cons (complete_aux p (fun t ht => hr t (by simp [ProofList.terms, ht])))
      (complete_list ps (fun t ht => hr t (by simp [ProofList.terms, ht])))
end

end

/-! ## The final e-graph -/

theorem union_term_eq (eg: SlottedEGraph) (x y: Term) : union_term eg x y =
    union_rebuild (add_term (add_term eg x).1 y).1 (add_term eg x).2 (add_term (add_term eg x).1 y).2 := rfl

theorem foldl_union_term_facts (l: List Equation) (hl: ∀ e ∈ l, e ∈ input) {eg: SlottedEGraph}
    (I: SoundInv input eg) (hwf: WF eg) (hC: Closed eg) (P: List Equation)
    (hP: ∀ u w, (u, w) ∈ P → ∃ a b, Rep eg u a ∧ Rep eg w b ∧ EQ eg a b) :
    Closed (l.foldl (fun eg (x, y) => union_term eg x y) eg) ∧
    ∀ u w, (u, w) ∈ P ++ l → ∃ a b, Rep (l.foldl (fun eg (x, y) => union_term eg x y) eg) u a ∧
      Rep (l.foldl (fun eg (x, y) => union_term eg x y) eg) w b ∧
      EQ (l.foldl (fun eg (x, y) => union_term eg x y) eg) a b := by
  induction l generalizing eg P with
  | nil => exact ⟨hC, fun u w h => hP u w (by simpa using h)⟩
  | cons e l ih =>
    obtain ⟨x, y⟩ := e
    let R1 := sound_add_term I hwf x
    let R2 := sound_add_term R1.I' R1.wf y
    let eg3 := union_term eg x y
    have h3 : eg3 = union_rebuild (add_term (add_term eg x).1 y).1 (add_term eg x).2 (add_term (add_term eg x).1 y).2 :=
      union_term_eq eg x y
    have hva := R2.mono _ R1.valid
    have hxy : (x, y) ∈ input := hl (x, y) List.mem_cons_self
    -- `ax ~ x ~ y ~ ay`
    let px : Proof input x (R2.I'.inst (add_term eg x).2) := (R2.ext.inst_eq R1.valid).symm ▸ R1.proof
    let p : Proof input (R2.I'.inst (add_term eg x).2) (R2.I'.inst (add_term (add_term eg x).1 y).2) :=
      Proof.Trans _ _ _ (Proof.Sym _ _ px) (Proof.Trans _ _ _ (Proof.Axiom x y hxy) R2.proof)
    have g1 := grows_add_term I hwf x
    have g2 := grows_add_term R1.I' R1.wf y
    have CU := cmpl_union_rebuild R2.I' (closed_add_term R1.I' (closed_add_term I hC x) y) hva R2.valid p
    have g3 : Grows (add_term (add_term eg x).1 y).1 eg3 := h3 ▸ CU.1
    have hC3 : Closed eg3 := h3 ▸ CU.2.2
    have hS := sound_union_term I hwf (hl (x, y) List.mem_cons_self)
    have hP' : ∀ u w, (u, w) ∈ P ++ [(x, y)] → ∃ a b, Rep eg3 u a ∧ Rep eg3 w b ∧ EQ eg3 a b := by
      intro u w h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨a, b, ha, hb, hab⟩ := hP u w h
        have g := g1.trans (g2.trans g3)
        exact ⟨a, b, ha.mono g, hb.mono g, g.eq a b hab⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, _, ((rep_add_term I hwf u).mono g2).mono g3, (rep_add_term R1.I' R1.wf w).mono g3, ?_⟩
        exact h3 ▸ CU.2.1
    have := ih (fun e he => hl e (List.mem_cons_of_mem _ he)) hS.1 hS.2 hC3 (P ++ [(x, y)]) hP'
    exact ⟨this.1, fun u w h => this.2 u w (by simpa using h)⟩

theorem equate_all_facts (input: Input) :
    Closed (equate_all input) ∧
    ∀ u w, (u, w) ∈ input → ∃ a b, Rep (equate_all input) u a ∧ Rep (equate_all input) w b ∧
      EQ (equate_all input) a b := by
  have := foldl_union_term_facts input (fun _ h => h) sound_empty wf_empty closed_empty [] (by simp)
  exact ⟨this.1, fun u w h => this.2 u w (by simpa using h)⟩

/-! ## Completeness -/

theorem term_is_eq_complete (input: Input) (x y: Term) (p: Proof input x y) :
    term_is_eq (equate_all input) x y = true := by
  let E := equate_all input
  obtain ⟨hCE, hax⟩ := equate_all_facts input
  let I := (sound_equate_all input).1
  have hwf := (sound_equate_all input).2
  let R1 := sound_add_term I hwf x
  let R2 := sound_add_term R1.I' R1.wf y
  let E2 := (add_term (add_term E x).1 y).1
  let ax := (add_term E x).2
  let ay := (add_term (add_term E x).1 y).2
  have hgoal : term_is_eq E x y = is_eq E2 ax ay := rfl
  have hC2 : Closed E2 := closed_add_term R1.I' (closed_add_term I hCE x) y
  have g12 := (grows_add_term I hwf x).trans (grows_add_term R1.I' R1.wf y)
  obtain ⟨⟨IG⟩, -, gG, hrG, heG, hcG⟩ := add_all_facts R2.I' R2.wf p.terms
  let G := add_all E2 p.terms
  have hCG : Closed G := hcG hC2
  have hx : Rep G x ax := ((rep_add_term I hwf x).mono (grows_add_term R1.I' R1.wf y)).mono gG
  have hy : Rep G y ay := (rep_add_term R1.I' R1.wf y).mono gG
  have hax' : ∀ u w, (u, w) ∈ input → ∃ a b, Rep G u a ∧ Rep G w b ∧ EQ G a b := by
    intro u w h
    obtain ⟨a, b, ha, hb, hab⟩ := hax u w h
    have g := g12.trans gG
    exact ⟨a, b, ha.mono g, hb.mono g, g.eq a b hab⟩
  have hxy := complete_aux IG hCG hax' p hrG
  have h := (((val_eq hCG hx).symm hCG.wf).trans hCG.wf hxy).trans hCG.wf (val_eq hCG hy)
  rw [hgoal, ← heG ax ay (R2.mono _ R1.valid) R2.valid]
  exact h.2.2

end Slotted
