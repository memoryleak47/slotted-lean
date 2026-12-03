module

public import SlottedLean.Soundness.Union

@[expose] public section

/-! Soundness of `rebuild_hashcons`: re-canonicalizing every hashcons entry. -/

namespace Slotted

variable {input: Input}

/-! ## Unfolding `rebuild_hashcons` -/

abbrev RHState := UnionFind × Std.HashMap Node AppliedId × List (AppliedId × AppliedId) × Bool

def gr (st: RHState) : SlottedEGraph := { uf := st.1, hashcons := st.2.1 }

def rh_shrink (uf: UnionFind) (x: AppliedId) (keep: List Slot) (shrunk: Bool) : UnionFind × AppliedId × Bool :=
  match uf.shrink x keep with
  | some (uf, x) => (uf, x, true)
  | none => (uf, uf.find x, shrunk)

def rh_step (eg: SlottedEGraph) (st: RHState) (n: Node) (x0: AppliedId) : RHState :=
  let shape := (strong_shape_all st.1 (canon_node { uf := st.1, hashcons := eg.hashcons } n)).1
  let all := (strong_shape_all st.1 (canon_node { uf := st.1, hashcons := eg.hashcons } n)).2
  let slots := all.headD []
  let r := rh_shrink st.1 x0 (slots.filter (· ∉ n.bound_slots)) st.2.2.2
  let x : AppliedId := ⟨r.2.1.id, r.2.1.args.map (slots.idxOf ·)⟩
  let fu := all.map (fun slots' => (rename_dense slots x, rename_dense slots' x)) ++ st.2.2.1
  match st.2.1[shape]? with
  | some y => (r.1, st.2.1, (x, y) :: fu, r.2.2)
  | none => (r.1, st.2.1.insert shape x, fu, r.2.2)

def rh_finish (st: RHState) (acc: List (AppliedId × AppliedId)) : SlottedEGraph × List (AppliedId × AppliedId) :=
  if st.2.2.2 = true then rebuild_hashcons (gr st) (acc ++ st.2.2.1) else (gr st, acc ++ st.2.2.1)

theorem rebuild_hashcons_eq (eg: SlottedEGraph) (acc: List (AppliedId × AppliedId)) :
    rebuild_hashcons eg acc = rh_finish (eg.hashcons.fold (rh_step eg) (eg.uf, ∅, [], false)) acc := by
  rw [rebuild_hashcons.eq_1]
  rfl

/-! ## Helpers -/

theorem canon_node_uf {A B: SlottedEGraph} (h: A.uf = B.uf) (n: Node) : canon_node A n = canon_node B n := by
  cases n <;> simp [canon_node, h]

theorem bound_slots_variant {uf: UnionFind} {eg: SlottedEGraph} {n v: Node}
    (hv: v ∈ node_variants uf (canon_node eg n)) : v.bound_slots = n.bound_slots := by
  cases n with
  | Var s => simp [canon_node, node_variants] at hv; subst hv; rfl
  | Bind w x =>
    simp only [canon_node, node_variants, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv; rfl
  | App f xs =>
    simp only [canon_node, node_variants, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv; rfl

theorem slots_map_slots (f: Slot → Slot) (n: Node) : (n.map_slots f).slots = n.slots.map f := by
  cases n with
  | Var s => simp [Node.map_slots, Node.slots]
  | Bind v x => simp [Node.map_slots, Node.slots, AppliedId.map_slots]
  | App g xs => simp [Node.map_slots, Node.slots, AppliedId.map_slots, List.map_flatMap, List.flatMap_map]

theorem nt_eq {eg eg': SlottedEGraph} {I: SoundInv input eg} {I': SoundInv input eg'} (h: I.Extends I')
    {t: Node} (ht: NodeValid eg t) : node_term I'.rep t = node_term I.rep t :=
  node_term_congr t (fun c hc => h c.id (ht c hc).1)

theorem shrink_none_sub {uf: UnionFind} {x: AppliedId} {keep: List Slot} (h: uf.shrink x keep = none) :
    ∀ s ∈ (uf.find x).args, s ∈ keep := by
  rw [shrink_eq] at h
  split at h
  · rename_i he
    intro s hs
    simp [List.isEmpty_iff] at he
    exact he s hs
  · simp at h

theorem shrink_args_sub {eg: SlottedEGraph} (hwf: WF eg) {x: AppliedId} (hx: Valid eg x) {keep: List Slot}
    {uf': UnionFind} {x': AppliedId} (h: eg.uf.shrink x keep = some (uf', x')) : ∀ s ∈ x'.args, s ∈ keep := by
  rw [shrink_eq] at h
  split at h
  · simp at h
  · have h' := Option.some.inj h
    rw [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have hx0 := valid_find hwf x hx
    generalize hx0e : eg.uf.find x = x0 at hx0 ⊢
    have hfind : (shrink_uf eg.uf x0 (shrink_kept eg.uf x0 keep)).find x0 =
        apply_uf_entry x0 ⟨eg.num_classes, shrink_kept eg.uf x0 keep⟩ :=
      find_moved (eg := shrunk eg x0 (shrink_kept eg.uf x0 keep)) rfl (Nat.ne_of_gt hx0.1)
        (by simp [SlottedEGraph.is_leader, shrunk_cls_new hx0.1, new_class])
        (by rw [shrunk_cls_x0 hx0.1])
    rw [hfind]
    intro s hs
    simp only [apply_uf_entry, List.mem_map] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    simp only [shrink_kept, kept_of, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
    obtain ⟨hkn, hkc⟩ := hk
    have hkl : k < x0.args.length := by rw [hx0.2.2]; exact hkn
    by_contra hnk
    apply hkc
    refine mem_closure_of.mpr ⟨k, ?_, List.range (eg.arity x0.id), hwf.group_id x0.id hx0.1, ?_⟩
    · rw [List.getD_eq_getElem _ _ hkl] at hnk
      refine List.mem_map.mpr ⟨x0.args[k], List.mem_filter.mpr ⟨List.getElem_mem hkl, by simpa using hnk⟩, ?_⟩
      exact idxOf_getElem_nodup hx0.2.1 hkl
    · have hk' : k < eg.arity x0.id := hkn
      rw [List.getD_eq_getElem _ _ (by simpa using hk')]
      simp

/-! ## Shrinking (or finding) the applied-id of an entry -/

structure RSResult {eg: SlottedEGraph} (I: SoundInv input eg) (x0: AppliedId) (keep: List Slot) (sh: Bool)
    (r: UnionFind × AppliedId × Bool) : Type extends UFStep I r.1 where
  valid : Valid { eg with uf := r.1 } r.2.1
  proof : Proof input (I.inst x0) (I'.inst r.2.1)
  sub : ∀ s ∈ r.2.1.args, s ∈ keep
  meas : (r.1 = eg.uf ∧ r.2.2 = sh) ∨ (MLt (μ { eg with uf := r.1 }) (μ eg) ∧ r.2.2 = true)

def sound_rh_shrink {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x0: AppliedId} (hx0: Valid eg x0)
    {keep: List Slot} {T: Term} (hT: Irr input T keep) (p: Proof input (I.inst x0) T) (sh: Bool) :
    RSResult I x0 keep sh (rh_shrink eg.uf x0 keep sh) :=
  match hs : eg.uf.shrink x0 keep with
  | some (uf', x') =>
    let R := sound_shrink I hwf hx0 hT p hs
    have heq : rh_shrink eg.uf x0 keep sh = (uf', x', true) := by simp [rh_shrink, hs]
    by
      rw [heq]
      exact { toUFStep := R.toUFStep, valid := R.valid, proof := R.proof
              sub := shrink_args_sub hwf hx0 hs, meas := Or.inr ⟨R.lt, rfl⟩ }
  | none =>
    have heq : rh_shrink eg.uf x0 keep sh = (eg.uf, eg.uf.find x0, sh) := by simp [rh_shrink, hs]
    by
      rw [heq]
      exact { toUFStep := UFStep.refl I hwf, valid := valid_find hwf x0 hx0, proof := sound_find I hwf x0 hx0
              sub := shrink_none_sub hs, meas := Or.inl ⟨rfl, rfl⟩ }

/-! ## Inserting into the hashcons -/

section
variable {eg: SlottedEGraph} (I: SoundInv input eg) {shape: Node} {x: AppliedId}

def sound_insert (E: Proof input (node_term I.rep shape) (I.inst x)) :
    SoundInv input { eg with hashcons := eg.hashcons.insert shape x } where
  rep := I.rep
  irrelevant := I.irrelevant
  leader := I.leader
  group := I.group
  hashcons := fun n y h =>
    if hn : shape = n then by
      subst hn
      have : y = x := by simp at h; exact h.symm
      subst this
      exact E
    else by
      have h' : eg.hashcons[n]? = some y := by simpa [Std.HashMap.getElem?_insert, hn] using h
      exact I.hashcons n y h'

theorem wf_insert (hwf: WF eg) (hshape: NodeValid eg shape) (hx: Valid eg x) (hs: ∀ s ∈ x.args, s ∈ shape.slots) :
    WF { eg with hashcons := eg.hashcons.insert shape x } := by
  constructor
  · exact hwf.leader_valid
  · exact hwf.leader_self
  · exact hwf.leader_decreasing
  · exact hwf.group_perm
  · exact hwf.group_id
  · exact hwf.group_closed
  · intro n y h
    by_cases hn : shape = n
    · subst hn
      have : y = x := by simp at h; exact h.symm
      subst this
      exact ⟨hx, hshape⟩
    · have h' : eg.hashcons[n]? = some y := by simpa [Std.HashMap.getElem?_insert, hn] using h
      exact hwf.hashcons_valid n y h'
  · intro n y h
    by_cases hn : shape = n
    · subst hn
      have : y = x := by simp at h; exact h.symm
      subst this
      exact hs
    · have h' : eg.hashcons[n]? = some y := by simpa [Std.HashMap.getElem?_insert, hn] using h
      exact hwf.hashcons_slots n y h'

end

/-! ## The fold invariant -/

structure RHInv {eg: SlottedEGraph} (I: SoundInv input eg) (st: RHState) : Type where
  I' : SoundInv input (gr st)
  ext : I.Extends I'
  wf : WF (gr st)
  mono : ∀ x, Valid eg x → Valid (gr st) x
  fv : ∀ e ∈ st.2.2.1, Valid (gr st) e.1 ∧ Valid (gr st) e.2
  fp : ∀ e ∈ st.2.2.1, Proof input (I'.inst e.1) (I'.inst e.2)
  le : MLe (μ (gr st)) (μ eg)
  lt : st.2.2.2 = true → MLt (μ (gr st)) (μ eg)

def rh_init {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) : RHInv I (eg.uf, ∅, [], false) where
  I' := { rep := I.rep
          irrelevant := I.irrelevant
          leader := I.leader
          group := I.group
          hashcons := fun n x h => absurd h (by simp [gr]) }
  ext := fun _ _ => rfl
  wf := { leader_valid := hwf.leader_valid
          leader_self := hwf.leader_self
          leader_decreasing := hwf.leader_decreasing
          group_perm := hwf.group_perm
          group_id := hwf.group_id
          group_closed := hwf.group_closed
          hashcons_valid := fun n x h => absurd h (by simp [gr])
          hashcons_slots := fun n x h => absurd h (by simp [gr]) }
  mono := fun _ h => h
  fv := fun _ h => absurd h (by simp)
  fp := fun _ h => absurd h (by simp)
  le := Or.inl rfl
  lt := fun h => absurd h (by simp)

/-! ## One step of the fold -/

def rh_step_sound {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {st: RHState} (Inv: RHInv I st)
    (n: Node) (x0: AppliedId) (h: eg.hashcons[n]? = some x0) : RHInv I (rh_step eg st n x0) :=
  let Gc := gr st
  let Ic := Inv.I'
  have hwfc : WF Gc := Inv.wf
  have hn0 := hwf.hashcons_valid n x0 h
  have hn : NodeValid Gc n := fun c hc => Inv.mono c (hn0.2 c hc)
  have hx0 : Valid Gc x0 := Inv.mono x0 hn0.1
  let p0 : Proof input (node_term Ic.rep n) (Ic.inst x0) := by
    rw [nt_eq Inv.ext (fun c hc => hn0.2 c hc), Inv.ext.inst_eq hn0.1]
    exact I.hashcons n x0 h
  let nc := canon_node { uf := st.1, hashcons := eg.hashcons } n
  have hnc_eq : nc = canon_node Gc n := canon_node_uf rfl n
  have hnc : NodeValid Gc nc := by rw [hnc_eq]; exact valid_canon hwfc hn
  let pc : Proof input (node_term Ic.rep n) (node_term Ic.rep nc) := by
    rw [hnc_eq]; exact sound_canon Ic hwfc n hn
  let shape := (strong_shape_all st.1 nc).1
  let all := (strong_shape_all st.1 nc).2
  let slots := all.headD []
  have hslots : slots ∈ all := headD_mem (strong_shape_all_ne_nil (mem_node_variants_self hwfc hnc))
  have facts := strong_shape_facts hwfc hnc hslots
  let keep := slots.filter (· ∉ n.bound_slots)
  let w := strong_shape_witness st.1 nc slots hslots
  have hv : w.1 ∈ node_variants Gc.uf nc := w.2.1
  have hw : weak_shape w.1 = (shape, slots) := w.2.2
  have hvv : NodeValid Gc w.1 := valid_variant hwfc hnc hv
  have hT : Irr input (node_term Ic.rep w.1) keep :=
    (irr_node_term Ic w.1 hvv).mono (fun s hs => by
      have spec := weak_shape_spec w.1
      rw [hw] at spec
      simp only at spec
      simp only [List.mem_filter, decide_eq_true_eq] at hs
      simp only [keep, List.mem_filter, decide_eq_true_eq]
      rw [bound_slots_variant (eg := { uf := st.1, hashcons := eg.hashcons }) hv] at hs
      refine ⟨?_, hs.2⟩
      have h1 := hs.1
      rw [← spec.2.2, slots_map_slots] at h1
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1
      exact getD_mem (spec.2.1 t ht))
  let pT : Proof input (Ic.inst x0) (node_term Ic.rep w.1) :=
    Proof.Trans _ _ _ (Proof.Sym _ _ p0) (Proof.Trans _ _ _ pc (sound_variant Ic nc w.1 hnc hv))
  let r := rh_shrink st.1 x0 keep st.2.2.2
  let R : RSResult (eg := Gc) Ic x0 keep st.2.2.2 r := sound_rh_shrink Ic hwfc hx0 hT pT st.2.2.2
  let G1 : SlottedEGraph := { uf := r.1, hashcons := st.2.1 }
  let I1 : SoundInv input G1 := R.I'
  have hwf1 : WF G1 := R.wf
  have ext1 : Ic.Extends I1 := R.ext
  let x1 := r.2.1
  have hx1 : Valid G1 x1 := R.valid
  have hx1s : ∀ s ∈ x1.args, s ∈ slots := fun s hs => (List.mem_filter.mp (R.sub s hs)).1
  let x' : AppliedId := ⟨x1.id, x1.args.map (slots.idxOf ·)⟩
  have hx'lt : ∀ s ∈ x'.args, s < slots.length := by
    intro s hs
    simp only [x', List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact List.idxOf_lt_length_iff.mpr (hx1s t ht)
  have hx' : Valid G1 x' :=
    ⟨hx1.1, hx1.2.1.map_on (fun a ha b _ hab => (List.idxOf_inj (hx1s a ha)).mp hab), by simp [x', hx1.2.2]⟩
  have hshape : NodeValid Gc shape := facts.2.2.2
  have ent_shape : node_term I1.rep shape = node_term Ic.rep shape := nt_eq ext1 hshape
  have ent_nc : node_term I1.rep nc = node_term Ic.rep nc := nt_eq ext1 hnc
  let SS (sl: List Slot) (hsl: sl ∈ all) :
      Proof input (node_term I1.rep nc) (rename (Renaming.extend (List.range sl.length) sl) (node_term I1.rep shape)) := by
    rw [ent_nc, ent_shape]; exact sound_strong_shape Ic hwfc hnc sl hsl
  let C : Proof input (node_term I1.rep nc) (I1.inst x1) := by
    rw [ent_nc]
    exact Proof.Trans _ _ _ (Proof.Sym _ _ pc) (Proof.Trans _ _ _ p0 R.proof)
  let m := Renaming.extend (List.range slots.length) slots
  have hmsymm : ∀ s ∈ x1.args, m.symm s = slots.idxOf s := by
    intro s hs
    rw [Equiv.symm_apply_eq]
    have hlt := List.idxOf_lt_length_iff.mpr (hx1s s hs)
    rw [extend_range_apply facts.1 hlt, List.getElem_idxOf]
  have hround : ∀ t, rename m.symm (rename m t) = t := fun t => by
    rw [← rename_trans, Equiv.self_trans_symm, rename_refl]
  -- the new entry `shape ↦ x'` is sound.
  let E : Proof input (node_term I1.rep shape) (I1.inst x') :=
    let e1 := Proof.Rename _ _ m.symm (Proof.Sym _ _ (SS slots hslots))
    let e2 := Proof.Rename _ _ m.symm C
    let e3 := inst_rename hx1.2.1 (I1.irr hx1) m.symm
    have hmap : x1.args.map m.symm = x'.args := List.map_congr_left hmsymm
    by
      rw [hround] at e1
      rw [hmap] at e3
      exact Proof.Trans _ _ _ e1 (Proof.Trans _ _ _ e2 e3)
  let W (sl: List Slot) (hsl: sl ∈ all) : Proof input (node_term I1.rep nc) (I1.inst (rename_dense sl x')) :=
    have hlen : slots.length = sl.length := strong_shape_length_eq hslots hsl
    have facts' := strong_shape_facts hwfc hnc hsl
    let msl := Renaming.extend (List.range sl.length) sl
    have hmap : x'.args.map msl = x'.args.map (sl.getD · 0) := List.map_congr_left (fun s hs => by
      have hs' : s < sl.length := hlen ▸ hx'lt s hs
      rw [extend_range_apply facts'.1 hs', List.getD_eq_getElem _ _ hs'])
    let a := SS sl hsl
    let b := Proof.Rename _ _ msl E
    let c := inst_rename hx'.2.1 (I1.irr hx') msl
    by
      rw [hmap] at c
      exact Proof.Trans _ _ _ a (Proof.Trans _ _ _ b c)
  let newfu := all.map (fun sl' => (rename_dense slots x', rename_dense sl' x'))
  have nfv : ∀ e ∈ newfu, Valid G1 e.1 ∧ Valid G1 e.2 := by
    intro e he
    obtain ⟨sl', hsl', rfl⟩ := List.mem_map.mp he
    have facts' := strong_shape_facts hwfc hnc hsl'
    have hlen := strong_shape_length_eq hslots hsl'
    exact ⟨valid_rename_dense hx' facts.1 hx'lt, valid_rename_dense hx' facts'.1 (fun s hs => hlen ▸ hx'lt s hs)⟩
  let nfp : ∀ e ∈ newfu, Proof input (I1.inst e.1) (I1.inst e.2) := fun e he =>
    have hex : ∃ sl' ∈ all, decide ((rename_dense slots x', rename_dense sl' x') = e) = true := by
      obtain ⟨sl', hsl', rfl⟩ := List.mem_map.mp he
      exact ⟨sl', hsl', by simp⟩
    let wt := find_witness all _ hex
    have heq : (rename_dense slots x', rename_dense wt.1 x') = e := of_decide_eq_true wt.2.2
    by
      rw [← heq]
      exact Proof.Trans _ _ _ (Proof.Sym _ _ (W slots hslots)) (W wt.1 wt.2.1)
  have ofv : ∀ e ∈ st.2.2.1, Valid G1 e.1 ∧ Valid G1 e.2 :=
    fun e he => ⟨R.mono _ (Inv.fv e he).1, R.mono _ (Inv.fv e he).2⟩
  let ofp : ∀ e ∈ st.2.2.1, Proof input (I1.inst e.1) (I1.inst e.2) := fun e he => by
    rw [ext1.inst_eq (Inv.fv e he).1, ext1.inst_eq (Inv.fv e he).2]; exact Inv.fp e he
  have afv : ∀ e ∈ newfu ++ st.2.2.1, Valid G1 e.1 ∧ Valid G1 e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact nfv e he
    · exact ofv e he
  let afp : ∀ e ∈ newfu ++ st.2.2.1, Proof input (I1.inst e.1) (I1.inst e.2) := fun e he =>
    if h1 : e ∈ newfu then nfp e h1 else ofp e ((List.mem_append.mp he).resolve_left h1)
  have hμ : r.1 = Gc.uf → μ G1 = μ Gc := fun h1 => by
    show μ { Gc with uf := r.1 } = μ Gc; rw [h1]
  have le1 : MLe (μ G1) (μ eg) := by
    rcases R.meas with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [hμ h1]; exact Inv.le
    · exact Or.inr (h1.trans_le Inv.le)
  have lt1 : r.2.2 = true → MLt (μ G1) (μ eg) := by
    intro hr
    rcases R.meas with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rw [hμ h1]; exact Inv.lt (h2 ▸ hr)
    · exact h1.trans_le Inv.le
  have hext : I.Extends I1 := Inv.ext.trans ext1 (num_classes_mono Inv.mono hwf)
  have hmono : ∀ x, Valid eg x → Valid G1 x := fun x h => R.mono x (Inv.mono x h)
  match hlook : st.2.1[shape]? with
  | some y =>
    have heq : rh_step eg st n x0 = (r.1, st.2.1, (x', y) :: (newfu ++ st.2.2.1), r.2.2) := by
      unfold rh_step
      dsimp only
      split
      · rename_i y' hy'
        have : some y' = some y := hy'.symm.trans hlook
        cases this
        rfl
      · rename_i hy'
        have : (none : Option AppliedId) = some y := hy'.symm.trans hlook
        cases this
    let ypf : Proof input (I1.inst x') (I1.inst y) := Proof.Trans _ _ _ (Proof.Sym _ _ E) (I1.hashcons shape y hlook)
    have hy : Valid G1 y := (hwf1.hashcons_valid shape y hlook).1
    by
      rw [heq]
      exact { I' := I1, ext := hext, wf := hwf1, mono := hmono
              fv := by
                intro e he
                rcases List.mem_cons.mp he with rfl | he
                · exact ⟨hx', hy⟩
                · exact afv e he
              fp := fun e he =>
                if h1 : e = (x', y) then by subst h1; exact ypf
                else afp e ((List.mem_cons.mp he).resolve_left h1)
              le := le1, lt := lt1 }
  | none =>
    have heq : rh_step eg st n x0 = (r.1, st.2.1.insert shape x', newfu ++ st.2.2.1, r.2.2) := by
      unfold rh_step
      dsimp only
      split
      · rename_i y' hy'
        have : some y' = none := hy'.symm.trans hlook
        cases this
      · rfl
    have hs : ∀ s ∈ x'.args, s ∈ shape.slots := fun s hs => facts.2.2.1 s (hx'lt s hs)
    by
      rw [heq]
      exact { I' := sound_insert I1 E, ext := hext
              wf := wf_insert hwf1 (fun c hc => R.mono c (hshape c hc)) hx' hs
              mono := hmono, fv := afv, fp := afp, le := le1, lt := lt1 }

def rh_fold {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) :
    (l: List (Node × AppliedId)) → (∀ e ∈ l, eg.hashcons[e.1]? = some e.2) → {st: RHState} → RHInv I st →
    RHInv I (l.foldl (fun a b => rh_step eg a b.1 b.2) st)
  | [], _, _, Inv => Inv
  | e :: l, hl, _, Inv =>
    rh_fold I hwf l (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
      (rh_step_sound I hwf Inv e.1 e.2 (hl e List.mem_cons_self))

/-! ## `rebuild_hashcons` -/

structure RHResult {eg: SlottedEGraph} (I: SoundInv input eg) (res: SlottedEGraph × List (AppliedId × AppliedId)) :
    Type where
  I' : SoundInv input res.1
  ext : I.Extends I'
  wf : WF res.1
  mono : ∀ x, Valid eg x → Valid res.1 x
  fv : ∀ e ∈ res.2, Valid res.1 e.1 ∧ Valid res.1 e.2
  fp : ∀ e ∈ res.2, Proof input (I'.inst e.1) (I'.inst e.2)
  le : MLe (μ res.1) (μ eg)

def sound_rebuild_hashcons {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg)
    (acc: List (AppliedId × AppliedId)) (av: ∀ e ∈ acc, Valid eg e.1 ∧ Valid eg e.2)
    (ap: ∀ e ∈ acc, Proof input (I.inst e.1) (I.inst e.2)) : RHResult I (rebuild_hashcons eg acc) :=
  let st := eg.hashcons.fold (rh_step eg) (eg.uf, ∅, [], false)
  let Inv : RHInv I st := by
    show RHInv I (eg.hashcons.fold (rh_step eg) (eg.uf, ∅, [], false))
    rw [Std.HashMap.fold_eq_foldl_toList]
    exact rh_fold I hwf _ (fun e he => Std.HashMap.mem_toList_iff_getElem?_eq_some.mp he) (rh_init I hwf)
  have hle := num_classes_mono Inv.mono hwf
  have av' : ∀ e ∈ acc ++ st.2.2.1, Valid (gr st) e.1 ∧ Valid (gr st) e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨Inv.mono _ (av e he).1, Inv.mono _ (av e he).2⟩
    · exact Inv.fv e he
  let ap' : ∀ e ∈ acc ++ st.2.2.1, Proof input (Inv.I'.inst e.1) (Inv.I'.inst e.2) := fun e he =>
    if h1 : e ∈ acc then by
      rw [Inv.ext.inst_eq (av e h1).1, Inv.ext.inst_eq (av e h1).2]; exact ap e h1
    else Inv.fp e ((List.mem_append.mp he).resolve_left h1)
  if hsh : st.2.2.2 = true then
    let R := sound_rebuild_hashcons Inv.I' Inv.wf (acc ++ st.2.2.1) av' ap'
    by
      rw [rebuild_hashcons_eq]
      show RHResult I (rh_finish st acc)
      unfold rh_finish
      rw [ite_eq_left hsh]
      exact { I' := R.I', ext := Inv.ext.trans R.ext hle, wf := R.wf
              mono := fun x h => R.mono x (Inv.mono x h)
              fv := R.fv, fp := R.fp, le := R.le.trans Inv.le }
  else by
    rw [rebuild_hashcons_eq]
    show RHResult I (rh_finish st acc)
    unfold rh_finish
    rw [ite_eq_right hsh]
    exact { I' := Inv.I', ext := Inv.ext, wf := Inv.wf, mono := Inv.mono, fv := av', fp := ap', le := Inv.le }
termination_by μ eg
decreasing_by exact MLt.lex (Inv.lt hsh)

end Slotted
