module

public import SlottedLean.Soundness.Restrict
public import SlottedLean.Soundness.Alloc
public import SlottedLean.Soundness.Measure

@[expose] public section

/-! Soundness of shrinking an e-class: `x0.id` points to a new e-class, which only keeps the positions `kept`. -/

namespace Slotted

variable {input: Input}

/-! ## Unfolding `shrink` -/

def shrink_kept (uf: UnionFind) (x0: AppliedId) (keep: List Slot) : List ℕ :=
  let c := uf.classes[x0.id]!
  kept_of c.arity (closure_of c.group ((x0.args.filter (· ∉ keep)).map (x0.args.idxOf ·)))

def new_class (c: Class) (kept: List ℕ) (k: ℕ) : Class :=
  { arity := kept.length, group := restrict_group c.group kept, leader := ⟨k, List.range kept.length⟩ }

def shrink_uf (uf: UnionFind) (x0: AppliedId) (kept: List ℕ) : UnionFind :=
  let c := uf.classes[x0.id]!
  ⟨(uf.classes ++ [new_class c kept uf.classes.length]).set x0.id { c with leader := ⟨uf.classes.length, kept⟩ }⟩

theorem shrink_eq (uf: UnionFind) (x: AppliedId) (keep: List Slot) :
    uf.shrink x keep =
      if ((uf.find x).args.filter (· ∉ keep)).isEmpty then none else
      some (shrink_uf uf (uf.find x) (shrink_kept uf (uf.find x) keep),
        (shrink_uf uf (uf.find x) (shrink_kept uf (uf.find x) keep)).find (uf.find x)) := rfl

def shrunk (eg: SlottedEGraph) (x0: AppliedId) (kept: List ℕ) : SlottedEGraph :=
  { eg with uf := shrink_uf eg.uf x0 kept }

theorem getElem!_set_cls (l: List Class) (i j: ℕ) (v: Class) (hi: i < l.length) :
    (l.set i v)[j]! = if i = j then v else l[j]! := by
  by_cases h : i = j
  · subst h; simp [hi]
  · simp [h]

section
variable {eg: SlottedEGraph} {x0: AppliedId} {kept: List ℕ}

theorem shrunk_num : (shrunk eg x0 kept).num_classes = eg.num_classes + 1 := by
  simp [shrunk, shrink_uf, SlottedEGraph.num_classes]

theorem shrunk_hashcons : (shrunk eg x0 kept).hashcons = eg.hashcons := rfl

variable (hx0: x0.id < eg.num_classes)
include hx0

theorem shrunk_cls_x0 : (shrunk eg x0 kept).cls x0.id = { eg.cls x0.id with leader := ⟨eg.num_classes, kept⟩ } := by
  simp only [shrunk, SlottedEGraph.cls, shrink_uf]
  rw [getElem!_set_cls _ _ _ _ (by simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hx0), ite_eq_left rfl]
  rfl

theorem shrunk_cls_new : (shrunk eg x0 kept).cls eg.num_classes = new_class (eg.cls x0.id) kept eg.num_classes := by
  simp only [shrunk, SlottedEGraph.cls, shrink_uf]
  rw [getElem!_set_cls _ _ _ _ (by simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hx0), ite_eq_right (Nat.ne_of_lt hx0)]
  exact getElem!_append_self

theorem shrunk_cls_lt {i: ℕ} (hi: i < eg.num_classes) (hne: i ≠ x0.id) : (shrunk eg x0 kept).cls i = eg.cls i := by
  simp only [shrunk, SlottedEGraph.cls, shrink_uf]
  rw [getElem!_set_cls _ _ _ _ (by simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hx0), ite_eq_right (Ne.symm hne)]
  exact getElem!_append_lt hi

theorem shrunk_arity_lt {i: ℕ} (hi: i < eg.num_classes) : (shrunk eg x0 kept).arity i = eg.arity i := by
  by_cases h : i = x0.id
  · subst h; simp [SlottedEGraph.arity, shrunk_cls_x0 hx0]
  · simp [SlottedEGraph.arity, shrunk_cls_lt hx0 hi h]

theorem shrunk_arity_new : (shrunk eg x0 kept).arity eg.num_classes = kept.length := by
  simp [SlottedEGraph.arity, shrunk_cls_new hx0, new_class]

theorem valid_shrunk {x: AppliedId} (hx: Valid eg x) : Valid (shrunk eg x0 kept) x :=
  ⟨by rw [shrunk_num]; exact Nat.lt_succ_of_lt hx.1, hx.2.1, by rw [shrunk_arity_lt hx0 hx.1]; exact hx.2.2⟩

end

/-! ## Restricting a representative to the kept positions -/

-- Position `kept[j]` becomes the new position `j`.
def restr (t: Term) (kept: List ℕ) : Term := rename (Renaming.extend kept (List.range kept.length)) t

section
variable {t: Term} {kept: List ℕ} (hnd: kept.Nodup) (hirr: Irr input t kept)
include hnd hirr

def restr_irr : Irr input (restr t kept) (List.range kept.length) :=
  (irr_rename hirr (Renaming.extend kept (List.range kept.length))).mono (fun s hs => by
    simp only [List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    rw [extend_apply kept (List.range kept.length) hnd List.nodup_range (by simp) j hj]
    simpa using hj)

-- An instance of `t` equals the instance of the restriction, with the kept positions.
def restr_inst {n: ℕ} (hlt: ∀ k ∈ kept, k < n) {a: List Slot} (ha: a.Nodup) (hla: a.length = n) :
    Proof input (inst t a) (inst (restr t kept) (kept.map (a.getD · 0))) := by
  have hb : (kept.map (a.getD · 0)).Nodup := nodup_map_getD hnd (fun j hj => hla ▸ hlt j hj) ha
  unfold inst restr
  rw [← rename_trans]
  apply hirr
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  have hj' : j < (kept.map (a.getD · 0)).length := by simpa using hj
  have hk : kept[j] < a.length := hla ▸ hlt _ (List.getElem_mem hj)
  have e1 := extend_apply kept (List.range kept.length) hnd List.nodup_range (by simp) j hj
  have e2 := extend_range_apply ha hk
  have e3 := extend_range_apply hb hj'
  simp only [List.getElem_range] at e1
  rw [Equiv.trans_apply, e1, e2, e3]
  simp [List.getElem?_eq_getElem hk]

-- Symmetries closed on the kept positions restrict to symmetries of the restriction.
def restr_sym {n: ℕ} (hlt: ∀ k ∈ kept, k < n) {σ: Perm} (hσ: IsPerm n σ) (hcl: ∀ k ∈ kept, σ.getD k 0 ∈ kept)
    (S: Sym input t n σ) : Sym input (restr t kept) kept.length (restrict_perm kept σ) :=
  let a := List.range n
  have ha : a.Nodup := List.nodup_range
  have hla : a.length = n := List.length_range
  let y := kept.map (a.getD · 0)
  have hy : y.Nodup := nodup_map_getD hnd (fun j hj => hla ▸ hlt j hj) ha
  let p1 := restr_inst hnd hirr hlt ha hla
  let p2 := S a ha hla
  let p3 := restr_inst hnd hirr hlt (hσ.variant_nodup ha hla) hσ.variant_length
  have q : Proof input (inst (restr t kept) y) (inst (restr t kept) ((restrict_perm kept σ).map (y.getD · 0))) := by
    rw [← restrict_variant hnd hlt hσ hcl a hla]
    exact Proof.Trans _ _ _ (Proof.Sym _ _ p1) (Proof.Trans _ _ _ p2 p3)
  sym_of_instance (restrict_isPerm hnd hlt hσ hcl) (restr_irr hnd hirr) hy (by simp [y]) q

end

/-! ## The invariants after shrinking -/

section
variable {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x0: AppliedId} {kept: List ℕ}
  (hx0: x0.id < eg.num_classes) (hnd: kept.Nodup) (hlt: ∀ k ∈ kept, k < eg.arity x0.id)
  (hcl: ∀ σ ∈ (eg.cls x0.id).group.perms, ∀ k ∈ kept, σ.getD k 0 ∈ kept)
include hx0 hnd hlt hcl

def sound_shrunk (hirr: Irr input (I.rep x0.id) kept) : SoundInv input (shrunk eg x0 kept) :=
  let R := restr (I.rep x0.id) kept
  let rep := fun i => if i = eg.num_classes then R else I.rep i
  have rep_lt : ∀ i < eg.num_classes, rep i = I.rep i := fun i hi => ite_eq_right (Nat.ne_of_lt hi)
  have rep_N : rep eg.num_classes = R := ite_eq_left rfl
  have lt_N : ∀ {i}, i < (shrunk eg x0 kept).num_classes → i ≠ eg.num_classes → i < eg.num_classes := by
    intro i hi hik; rw [shrunk_num] at hi; omega
  { rep
    irrelevant := fun i hi m m' hm =>
      if hik : i = eg.num_classes then by
        subst hik
        rw [rep_N]
        exact restr_irr hnd hirr m m' (fun s hs => hm s (by rw [shrunk_arity_new hx0]; simpa using hs))
      else by
        have hi' := lt_N hi hik
        rw [rep_lt i hi']
        exact I.irrelevant i hi' m m' (fun j hj => hm j (by rwa [shrunk_arity_lt hx0 hi']))
    leader := fun i hi args hargs hlen =>
      if hik : i = eg.num_classes then by
        subst hik
        simp only [shrunk_cls_new hx0, new_class, apply_uf_entry]
        rw [shrunk_arity_new hx0] at hlen
        rw [range_map_getD hlen]
        exact Proof.Refl _
      else if hix : i = x0.id then by
        subst hix
        simp only [shrunk_cls_x0 hx0, apply_uf_entry]
        rw [rep_N, rep_lt _ hx0]
        rw [shrunk_arity_lt hx0 hx0] at hlen
        exact restr_inst hnd hirr hlt hargs hlen
      else by
        have hi' := lt_N hi hik
        have hl := (hwf.leader_valid i hi').1
        rw [shrunk_cls_lt hx0 hi' hix, rep_lt i hi', rep_lt _ hl]
        exact I.leader i hi' args hargs (by rwa [shrunk_arity_lt hx0 hi'] at hlen)
    group := fun i hi p hp args hargs hlen =>
      if hik : i = eg.num_classes then by
        subst hik
        rw [rep_N]
        rw [shrunk_cls_new hx0] at hp
        rw [shrunk_arity_new hx0] at hlen
        have hex : ∃ σ ∈ (eg.cls x0.id).group.perms.toList, (restrict_perm kept σ == p) = true := by
          obtain ⟨σ, hσ, rfl⟩ := mem_restrict_group.mp hp
          exact ⟨σ, Std.HashSet.mem_toList.mpr hσ, by simp⟩
        let w := find_witness _ _ hex
        have hσ : w.1 ∈ (eg.cls x0.id).group.perms := Std.HashSet.mem_toList.mp w.2.1
        have hw : restrict_perm kept w.1 = p := by simpa using w.2.2
        rw [← hw]
        exact restr_sym hnd hirr hlt (hwf.group_perm _ hx0 _ hσ) (hcl _ hσ)
          (fun a ha hla => I.group _ hx0 _ hσ a ha hla) args hargs hlen
      else by
        have hi' := lt_N hi hik
        rw [rep_lt i hi']
        have hp' : p ∈ (eg.cls i).group.perms := by
          by_cases hix : i = x0.id
          · subst hix; rwa [shrunk_cls_x0 hx0] at hp
          · rwa [shrunk_cls_lt hx0 hi' hix] at hp
        exact I.group i hi' p hp' args hargs (by rwa [shrunk_arity_lt hx0 hi'] at hlen)
    hashcons := fun n x h => by
      rw [shrunk_hashcons] at h
      obtain ⟨hx, hc⟩ := hwf.hashcons_valid n x h
      rw [node_term_congr n (fun c hc' => rep_lt c.id (hc c hc').1)]
      show Proof input (node_term I.rep n) (inst (rep x.id) x.args)
      rw [rep_lt x.id hx.1]
      exact I.hashcons n x h }

theorem sound_shrunk_ext (hirr: Irr input (I.rep x0.id) kept) : I.Extends (sound_shrunk I hwf hx0 hnd hlt hcl hirr) :=
  fun i hi => ite_eq_right (Nat.ne_of_lt hi)

include hwf in
omit hnd in
theorem wf_shrunk (hk: kept.length < eg.arity x0.id) (hnd: kept.Nodup) : WF (shrunk eg x0 kept) := by
  have lt_N : ∀ {i}, i < (shrunk eg x0 kept).num_classes → i ≠ eg.num_classes → i < eg.num_classes := by
    intro i hi hik; rw [shrunk_num] at hi; omega
  have N_lt : eg.num_classes < (shrunk eg x0 kept).num_classes := by rw [shrunk_num]; omega
  have lift : ∀ {i}, i < eg.num_classes → i < (shrunk eg x0 kept).num_classes := by intro i hi; rw [shrunk_num]; omega
  have G_perm := hwf.group_perm x0.id hx0
  have hrp : ∀ σ ∈ (eg.cls x0.id).group.perms, IsPerm kept.length (restrict_perm kept σ) :=
    fun σ hσ => restrict_isPerm hnd hlt (G_perm σ hσ) (hcl σ hσ)
  constructor
  · intro i hi
    by_cases hik : i = eg.num_classes
    · subst hik
      simp only [shrunk_cls_new hx0, new_class, shrunk_arity_new hx0]
      exact ⟨N_lt, List.nodup_range, by simp, fun j hj => by simpa using hj⟩
    · have hi' := lt_N hi hik
      by_cases hix : i = x0.id
      · subst hix
        simp only [shrunk_cls_x0 hx0, shrunk_arity_new hx0, shrunk_arity_lt hx0 hx0]
        exact ⟨N_lt, hnd, trivial, hlt⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hwf.leader_valid i hi'
        simp only [shrunk_cls_lt hx0 hi' hix, shrunk_arity_lt hx0 hi', shrunk_arity_lt hx0 h1]
        exact ⟨lift h1, h2, h3, h4⟩
  · intro i hi hself
    by_cases hik : i = eg.num_classes
    · subst hik; simp [shrunk_cls_new hx0, new_class, shrunk_arity_new hx0]
    · have hi' := lt_N hi hik
      by_cases hix : i = x0.id
      · subst hix
        rw [shrunk_cls_x0 hx0] at hself
        exact absurd hself.symm (Nat.ne_of_lt hx0)
      · rw [shrunk_cls_lt hx0 hi' hix] at hself ⊢
        rw [shrunk_arity_lt hx0 hi']
        exact hwf.leader_self i hi' hself
  · intro i hi
    dsimp only
    intro hne
    by_cases hik : i = eg.num_classes
    · subst hik; simp [shrunk_cls_new hx0, new_class] at hne
    · have hi' := lt_N hi hik
      by_cases hix : i = x0.id
      · subst hix
        simp only [shrunk_cls_x0 hx0, shrunk_arity_new hx0, shrunk_arity_lt hx0 hx0]
        exact Or.inl hk
      · have h1 := (hwf.leader_valid i hi').1
        have h2 := hwf.leader_decreasing i hi'
        simp only [shrunk_cls_lt hx0 hi' hix, shrunk_arity_lt hx0 hi', shrunk_arity_lt hx0 h1] at hne ⊢
        exact h2 hne
  · intro i hi p hp
    by_cases hik : i = eg.num_classes
    · subst hik
      rw [shrunk_cls_new hx0] at hp
      rw [shrunk_arity_new hx0]
      obtain ⟨σ, hσ, rfl⟩ := mem_restrict_group.mp hp
      exact hrp σ hσ
    · have hi' := lt_N hi hik
      rw [shrunk_arity_lt hx0 hi']
      by_cases hix : i = x0.id
      · subst hix; rw [shrunk_cls_x0 hx0] at hp; exact hwf.group_perm _ hi' p hp
      · rw [shrunk_cls_lt hx0 hi' hix] at hp; exact hwf.group_perm i hi' p hp
  · intro i hi
    by_cases hik : i = eg.num_classes
    · subst hik
      rw [shrunk_cls_new hx0, shrunk_arity_new hx0]
      refine mem_restrict_group.mpr ⟨_, hwf.group_id x0.id hx0, ?_⟩
      exact restrict_id hnd hlt hlt
    · have hi' := lt_N hi hik
      rw [shrunk_arity_lt hx0 hi']
      by_cases hix : i = x0.id
      · subst hix; rw [shrunk_cls_x0 hx0]; exact hwf.group_id _ hi'
      · rw [shrunk_cls_lt hx0 hi' hix]; exact hwf.group_id i hi'
  · intro i hi a ha b hb
    by_cases hik : i = eg.num_classes
    · subst hik
      rw [shrunk_cls_new hx0] at ha hb ⊢
      obtain ⟨σ, hσ, rfl⟩ := mem_restrict_group.mp ha
      obtain ⟨τ, hτ, rfl⟩ := mem_restrict_group.mp hb
      refine mem_restrict_group.mpr ⟨compose σ τ, hwf.group_closed _ hx0 σ hσ τ hτ, ?_⟩
      exact (restrict_compose hnd hlt (G_perm σ hσ) (G_perm τ hτ) (hcl τ hτ)).symm
    · have hi' := lt_N hi hik
      by_cases hix : i = x0.id
      · subst hix; rw [shrunk_cls_x0 hx0] at ha hb ⊢; exact hwf.group_closed _ hi' a ha b hb
      · rw [shrunk_cls_lt hx0 hi' hix] at ha hb ⊢; exact hwf.group_closed i hi' a ha b hb
  · intro n x h
    rw [shrunk_hashcons] at h
    obtain ⟨hx, hc⟩ := hwf.hashcons_valid n x h
    exact ⟨valid_shrunk hx0 hx, fun c h' => valid_shrunk hx0 (hc c h')⟩
  · intro n x h
    rw [shrunk_hashcons] at h
    exact hwf.hashcons_slots n x h

end

/-! ## The measure decreases -/

theorem shrunk_lt {eg: SlottedEGraph} {x0: AppliedId} {kept: List ℕ} (hx0: x0.id < eg.num_classes)
    (hlead: eg.is_leader x0.id) (hk: kept.length < eg.arity x0.id) : MLt (μ (shrunk eg x0 kept)) (μ eg) := by
  have hcls : ∀ i < eg.num_classes, i ≠ x0.id → (shrunk eg x0 kept).cls i = eg.cls i :=
    fun i hi hne => shrunk_cls_lt hx0 hi hne
  have hx0' : ¬ (shrunk eg x0 kept).is_leader x0.id := by
    simp only [SlottedEGraph.is_leader, shrunk_cls_x0 hx0]
    exact Nat.ne_of_gt hx0
  have hNl : (shrunk eg x0 kept).is_leader eg.num_classes := by
    simp [SlottedEGraph.is_leader, shrunk_cls_new hx0, new_class]
  have e1 := sum_update hx0 (f := fun i => if eg.is_leader i then 1 else 0)
    (g := fun i => if (shrunk eg x0 kept).is_leader i then 1 else 0)
    (fun i hi hne => by simp only [SlottedEGraph.is_leader, hcls i hi hne])
  have e2 := sum_update hx0 (f := fun i => if eg.is_leader i then eg.arity i else 0)
    (g := fun i => if (shrunk eg x0 kept).is_leader i then (shrunk eg x0 kept).arity i else 0)
    (fun i hi hne => by simp only [SlottedEGraph.is_leader, SlottedEGraph.arity, hcls i hi hne])
  simp only [hx0', hNl, hlead, if_true, if_false] at e1 e2
  unfold MLt μ μ1 μ2
  simp only
  rw [shrunk_num, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [hNl, if_true, shrunk_arity_new hx0]
  omega

/-! ## Soundness of `shrink` -/

-- Everything we know after changing the union-find of `eg` to `uf'`.
structure UFStep {eg: SlottedEGraph} (I: SoundInv input eg) (uf': UnionFind) : Type where
  I' : SoundInv input { eg with uf := uf' }
  ext : I.Extends I'
  wf : WF { eg with uf := uf' }
  mono : ∀ x, Valid eg x → Valid { eg with uf := uf' } x

structure ShrinkResult {eg: SlottedEGraph} (I: SoundInv input eg) (x: AppliedId) (uf': UnionFind) (x': AppliedId) : Type
    extends UFStep I uf' where
  valid : Valid { eg with uf := uf' } x'
  proof : Proof input (I.inst x) (I'.inst x')
  lt : MLt (μ { eg with uf := uf' }) (μ eg)

theorem mem_foldl_filter {f: Perm → List ℕ} {p: ℕ} : (σs: List Perm) → (P: List ℕ) →
    (p ∈ σs.foldl (fun acc σ => acc.filter (· ∈ f σ)) P ↔ p ∈ P ∧ ∀ σ ∈ σs, p ∈ f σ)
  | [], P => by simp
  | σ :: σs, P => by
    rw [List.foldl_cons, mem_foldl_filter σs]
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto

def sound_shrink_core {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x: AppliedId} (hx: Valid eg x)
    {keep: List Slot} {T: Term} (hT: Irr input T keep) (p: Proof input (I.inst x) T)
    (hne: ((eg.uf.find x).args.filter (· ∉ keep)).isEmpty = false) :
    ShrinkResult I x (shrink_uf eg.uf (eg.uf.find x) (shrink_kept eg.uf (eg.uf.find x) keep))
      ((shrink_uf eg.uf (eg.uf.find x) (shrink_kept eg.uf (eg.uf.find x) keep)).find (eg.uf.find x)) :=
  let x0 := eg.uf.find x
  have hx0 : Valid eg x0 := valid_find hwf x hx
  let n := eg.arity x0.id
  let G := (eg.cls x0.id).group
  let R0 := (x0.args.filter (· ∉ keep)).map (x0.args.idxOf ·)
  let kept := kept_of n (closure_of G R0)
  have hkept : shrink_kept eg.uf x0 keep = kept := rfl
  have hperm : AllPerm n G.perms := hwf.group_perm x0.id hx0.1
  have hR0 : ∀ r ∈ R0, r < n := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have := List.idxOf_lt_length_iff.mpr (List.mem_filter.mp hs).1
    rw [hx0.2.2] at this
    exact this
  have hnd : kept.Nodup := List.nodup_range.filter _
  have hlt : ∀ k ∈ kept, k < n := fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1
  have hcl : ∀ σ ∈ G.perms, ∀ k ∈ kept, σ.getD k 0 ∈ kept :=
    fun σ hσ k hk => kept_closed hperm (hwf.group_closed x0.id hx0.1) hR0 hσ hk
  have hk : kept.length < n := by
    obtain ⟨s, hs1, hs2⟩ : ∃ s ∈ x0.args, s ∉ keep := by simpa using hne
    have hs : s ∈ x0.args.filter (· ∉ keep) := List.mem_filter.mpr ⟨hs1, by simpa using hs2⟩
    exact kept_length_lt hperm hR0 (hwf.group_id x0.id hx0.1) (List.mem_map_of_mem hs)
  -- the representative of `x0` only depends on the kept positions.
  let rep := I.rep x0.id
  have Iall : Irr input rep (List.range n) := by
    have := I.irr hx0; rw [hx0.2.2] at this; exact this
  let p0 : Proof input (inst rep x0.args) T := Proof.Trans _ _ _ (Proof.Sym _ _ (sound_find I hwf x hx)) p
  let D0 := depOn_of_proof Iall hx0.2.1 hx0.2.2 hT p0
  let K := (List.range n).filter (fun i => x0.args.getD i 0 ∈ keep)
  have hK : ∀ k ∈ K, k < n := fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1
  let σs := G.perms.toList
  let D1 := depOn_of_irr Iall (fun p hp => List.mem_range.mp hp)
  let D2 := D0.sym_all hK σs (fun σ hσ => hperm σ (Std.HashSet.mem_toList.mp hσ))
    (fun σ hσ => fun a ha hla => I.group x0.id hx0.1 σ (Std.HashSet.mem_toList.mp hσ) a ha hla)
    (List.range n) (fun p hp => List.mem_range.mp hp) D1
  have hsub : ∀ i ∈ σs.foldl (fun acc σ => acc.filter (· ∈ K.map (σ.getD · 0))) (List.range n), i ∈ kept := by
    intro i hi
    rw [mem_foldl_filter] at hi
    obtain ⟨hin, hall⟩ := hi
    refine List.mem_filter.mpr ⟨hin, ?_⟩
    simp only [decide_eq_true_eq]
    intro hred
    obtain ⟨r0, hr0, τ, hτ, hτr⟩ := mem_closure_of.mp hred
    obtain ⟨j, hjK, hj⟩ := List.mem_map.mp (hall τ (Std.HashSet.mem_toList.mpr hτ))
    have hjr : j = r0 := isPerm_getD_inj (hperm τ hτ) (hK j hjK) (hR0 r0 hr0) (hj.trans hτr.symm)
    subst hjr
    have hjin := (List.mem_filter.mp hjK).2
    simp only [decide_eq_true_eq] at hjin
    obtain ⟨s, hs, hsj⟩ := List.mem_map.mp hr0
    have hs' := List.mem_filter.mp hs
    have hidx : x0.args.getD j 0 = s := by
      rw [← hsj, List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hs'.1)]
      exact List.getElem_idxOf _
    rw [hidx] at hjin
    simp only [decide_eq_true_eq] at hs'
    exact hs'.2 hjin
  let hirr : Irr input rep kept := irr_of_depOn Iall (D2.mono hsub) hlt
  let I' := sound_shrunk I hwf hx0.1 hnd hlt hcl hirr
  have hwf' : WF (shrunk eg x0 kept) := wf_shrunk hwf hx0.1 hlt hcl hk hnd
  have hx0' : Valid (shrunk eg x0 kept) x0 := valid_shrunk hx0.1 hx0
  have ext := sound_shrunk_ext I hwf hx0.1 hnd hlt hcl hirr
  { I' := I'
    ext := ext
    wf := hwf'
    mono := fun _ h => valid_shrunk hx0.1 h
    valid := valid_find hwf' x0 hx0'
    proof := by
      have e : I'.inst x0 = I.inst x0 := ext.inst_eq hx0
      exact Proof.Trans _ _ _ (sound_find I hwf x hx) (e ▸ sound_find I' hwf' x0 hx0')
    lt := shrunk_lt hx0.1 (find_leader hwf x hx) hk }

def sound_shrink {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x: AppliedId} (hx: Valid eg x)
    {keep: List Slot} {T: Term} (hT: Irr input T keep) (p: Proof input (I.inst x) T)
    {uf': UnionFind} {x': AppliedId} (h: eg.uf.shrink x keep = some (uf', x')) : ShrinkResult I x uf' x' := by
  rw [shrink_eq] at h
  split at h
  · exact absurd h (by simp)
  · rename_i hne
    have h' := Option.some.inj h
    rw [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact sound_shrink_core I hwf hx hT p (by simpa using hne)

end Slotted
