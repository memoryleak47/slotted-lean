module

public import SlottedLean.Soundness.DepOn

@[expose] public section

/-! Combinatorics of shrinking: the redundant positions are closed under the group,
hence so are the kept positions, and restricting the group to them yields again a group. -/

namespace Slotted

theorem isPerm_getD_lt {n: ℕ} {σ: Perm} (hσ: IsPerm n σ) {i: ℕ} (hi: i < n) : σ.getD i 0 < n := by
  rw [List.getD_eq_getElem _ _ (hσ.length ▸ hi)]; exact hσ.lt (List.getElem_mem _)

theorem isPerm_getD_inj {n: ℕ} {σ: Perm} (hσ: IsPerm n σ) {i j: ℕ} (hi: i < n) (hj: j < n)
    (h: σ.getD i 0 = σ.getD j 0) : i = j := by
  have hnd : σ.Nodup := hσ.nodup_iff.mpr List.nodup_range
  rw [List.getD_eq_getElem _ _ (hσ.length ▸ hi), List.getD_eq_getElem _ _ (hσ.length ▸ hj)] at h
  exact hnd.getElem_inj_iff.mp h

theorem isPerm_getD_surj {n: ℕ} {σ: Perm} (hσ: IsPerm n σ) {j: ℕ} (hj: j < n) : ∃ i < n, σ.getD i 0 = j := by
  have : j ∈ σ := hσ.symm.subset (by simpa using hj)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem this
  exact ⟨i, hσ.length ▸ hi, List.getD_eq_getElem _ _ hi⟩

theorem idxOf_getElem_nodup {l: List ℕ} (hl: l.Nodup) {i: ℕ} (hi: i < l.length) : l.idxOf l[i] = i := by
  have h1 : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  have h2 := List.getElem_idxOf h1
  exact hl.getElem_inj_iff.mp h2

theorem getElem_idxOf_mem {l: List ℕ} {a: ℕ} (h: a ∈ l) : l[l.idxOf a]'(List.idxOf_lt_length_iff.mpr h) = a :=
  List.getElem_idxOf _

/-! ## Orbits -/

theorem mem_orbit {g: PermGroup} {i r: ℕ} : r ∈ orbit g i ↔ ∃ τ ∈ g.perms, τ.getD i 0 = r := by
  simp [orbit, List.mem_dedup, Std.HashSet.mem_toList]

-- The closure of the positions `R0` under the group.
def closure_of (g: PermGroup) (R0: List ℕ) : List ℕ := (R0.flatMap (orbit g)).dedup

theorem mem_closure_of {g: PermGroup} {R0: List ℕ} {r: ℕ} :
    r ∈ closure_of g R0 ↔ ∃ r0 ∈ R0, ∃ τ ∈ g.perms, τ.getD r0 0 = r := by
  simp only [closure_of, List.mem_dedup, List.mem_flatMap, mem_orbit]

section
variable {n: ℕ} {g: PermGroup} {R0: List ℕ}
  (hperm: AllPerm n g.perms) (hclosed: ∀ a ∈ g.perms, ∀ b ∈ g.perms, compose a b ∈ g.perms)
  (hR0: ∀ r ∈ R0, r < n)
include hperm hR0

theorem closure_of_lt {r: ℕ} (hr: r ∈ closure_of g R0) : r < n := by
  obtain ⟨r0, hr0, τ, hτ, rfl⟩ := mem_closure_of.mp hr
  exact isPerm_getD_lt (hperm τ hτ) (hR0 r0 hr0)

include hclosed in
theorem closure_of_closed {σ: Perm} (hσ: σ ∈ g.perms) {r: ℕ} (hr: r ∈ closure_of g R0) :
    σ.getD r 0 ∈ closure_of g R0 := by
  obtain ⟨r0, hr0, τ, hτ, rfl⟩ := mem_closure_of.mp hr
  refine mem_closure_of.mpr ⟨r0, hr0, compose σ τ, hclosed σ hσ τ hτ, ?_⟩
  have h1 : r0 < τ.length := (hperm τ hτ).length ▸ hR0 r0 hr0
  simp [compose, List.getD_eq_getElem _ _ h1, List.getElem?_eq_getElem h1]

-- The positions which are not redundant.
def kept_of (n: ℕ) (red: List ℕ) : List ℕ := (List.range n).filter (· ∉ red)

include hclosed in
-- The kept positions are closed under the group, as the redundant ones are, and the group consists of bijections.
theorem kept_closed {σ: Perm} (hσ: σ ∈ g.perms) {k: ℕ} (hk: k ∈ kept_of n (closure_of g R0)) :
    σ.getD k 0 ∈ kept_of n (closure_of g R0) := by
  have hσp := hperm σ hσ
  simp only [kept_of, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk ⊢
  refine ⟨isPerm_getD_lt hσp hk.1, fun hred => hk.2 ?_⟩
  let red := closure_of g R0
  have hnd : red.Nodup := List.nodup_dedup _
  have himg_nd : (red.map (σ.getD · 0)).Nodup := hnd.map_on (fun a ha b hb h =>
    isPerm_getD_inj hσp (closure_of_lt hperm hR0 ha) (closure_of_lt hperm hR0 hb) h)
  have hsub : red.map (σ.getD · 0) ⊆ red := fun r hr => by
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact closure_of_closed hperm hclosed hR0 hσ hr'
  have hp := (himg_nd.subperm hsub).perm_of_length_le (by simp)
  obtain ⟨r, hr, he⟩ := List.mem_map.mp (hp.symm.subset hred)
  rw [← isPerm_getD_inj hσp (closure_of_lt hperm hR0 hr) hk.1 he]
  exact hr

theorem kept_length_lt (hid: List.range n ∈ g.perms) {r0: ℕ} (hr0: r0 ∈ R0) :
    (kept_of n (closure_of g R0)).length < n := by
  have : (kept_of n (closure_of g R0)).length < (List.range n).length := by
    rw [kept_of, List.length_filter_lt_length_iff_exists]
    refine ⟨r0, List.mem_range.mpr (hR0 r0 hr0), ?_⟩
    simp only [decide_eq_true_eq, not_not]
    exact mem_closure_of.mpr ⟨r0, hr0, _, hid, by simp [hR0 r0 hr0]⟩
  simpa using this

end

/-! ## Restricting permutations -/

section
variable {n: ℕ} {kept: List ℕ} (hnd: kept.Nodup) (hlt: ∀ k ∈ kept, k < n)

theorem restrict_getD {σ: Perm} {j: ℕ} (hj: j < kept.length) :
    (restrict_perm kept σ).getD j 0 = kept.idxOf (σ.getD kept[j] 0) := by
  simp [restrict_perm, List.getElem?_eq_getElem hj]

include hnd hlt

theorem restrict_isPerm {σ: Perm} (hσ: IsPerm n σ) (hcl: ∀ k ∈ kept, σ.getD k 0 ∈ kept) :
    IsPerm kept.length (restrict_perm kept σ) := by
  unfold IsPerm restrict_perm
  have hmem : ∀ k ∈ kept, kept.idxOf (σ.getD k 0) < kept.length :=
    fun k hk => List.idxOf_lt_length_iff.mpr (hcl k hk)
  have hnd' : (kept.map (fun k => kept.idxOf (σ.getD k 0))).Nodup := hnd.map_on (fun a ha b hb h => by
    have h1 := (List.idxOf_inj (hcl a ha)).mp h
    exact isPerm_getD_inj hσ (hlt a ha) (hlt b hb) h1)
  apply (hnd'.subperm _).perm_of_length_le (by simp)
  intro j hj
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
  simpa using hmem k hk

theorem restrict_id (hk: ∀ k ∈ kept, k < n) : restrict_perm kept (List.range n) = List.range kept.length := by
  apply List.ext_getElem (by simp [restrict_perm])
  intro j h1 h2
  simp only [restrict_perm, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using hk _ (List.getElem_mem _)), List.getElem_range]
  exact idxOf_getElem_nodup hnd _

theorem restrict_compose {σ τ: Perm} (hσ: IsPerm n σ) (hτ: IsPerm n τ) (hcl: ∀ k ∈ kept, τ.getD k 0 ∈ kept) :
    compose (restrict_perm kept σ) (restrict_perm kept τ) = restrict_perm kept (compose σ τ) := by
  simp only [compose, restrict_perm, List.map_map]
  apply List.map_congr_left
  intro k hk
  have hτk := hcl k hk
  have hi : kept.idxOf (τ.getD k 0) < kept.length := List.idxOf_lt_length_iff.mpr hτk
  have hkτ : k < τ.length := hτ.length ▸ hlt k hk
  simp only [Function.comp_apply]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, getElem_idxOf_mem hτk]
  simp [List.getElem?_eq_getElem hkτ, List.getD_eq_getElem _ _ hkτ]

-- Picking the kept positions out of a variant of `a` yields the restricted variant of the kept part of `a`.
theorem restrict_variant {σ: Perm} (hσ: IsPerm n σ) (hcl: ∀ k ∈ kept, σ.getD k 0 ∈ kept)
    (a: List Slot) (ha: a.length = n) :
    kept.map ((σ.map (a.getD · 0)).getD · 0) = (restrict_perm kept σ).map ((kept.map (a.getD · 0)).getD · 0) := by
  simp only [restrict_perm, List.map_map]
  apply List.map_congr_left
  intro k hk
  have hσk := hcl k hk
  have hi : kept.idxOf (σ.getD k 0) < kept.length := List.idxOf_lt_length_iff.mpr hσk
  have hkσ : k < σ.length := hσ.length ▸ hlt k hk
  simp only [Function.comp_apply]
  have e1 : (σ.map (a.getD · 0)).getD k 0 = a.getD (σ.getD k 0) 0 := by
    simp [List.getElem?_eq_getElem hkσ, List.getD_eq_getElem _ _ hkσ]
  have e2 : (kept.map (a.getD · 0)).getD (kept.idxOf (σ.getD k 0)) 0 = a.getD (σ.getD k 0) 0 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, getElem_idxOf_mem hσk]
  rw [e1, e2]

end

theorem mem_restrict_group {g: PermGroup} {kept: List ℕ} {p: Perm} :
    p ∈ (restrict_group g kept).perms ↔ ∃ σ ∈ g.perms, restrict_perm kept σ = p := by
  simp [restrict_group, Std.HashSet.mem_ofList, Std.HashSet.mem_toList]

end Slotted
