module

public import SlottedLean.Soundness.Shrink
public import SlottedLean.Soundness.AddTerm

@[expose] public section

/-! Soundness of `shrink_union`: shrinking two equal applied-ids until they use the same slots. -/

namespace Slotted

variable {input: Input}

/-! ## Composing union-find steps -/

def UFStep.refl {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) : UFStep I eg.uf where
  I' := I
  ext := fun _ _ => rfl
  wf := hwf
  mono := fun _ h => h

def UFStep.trans {eg: SlottedEGraph} {I: SoundInv input eg} {uf1 uf2: UnionFind} (S1: UFStep I uf1)
    (hwf: WF eg) (S2: UFStep (eg := { eg with uf := uf1 }) S1.I' uf2) : UFStep I uf2 where
  I' := S2.I'
  ext := S1.ext.trans S2.ext (num_classes_mono S1.mono hwf)
  wf := S2.wf
  mono := fun x h => S2.mono x (S1.mono x h)

-- Re-canonicalizing after a union-find step.
def UFStep.refind {eg: SlottedEGraph} {I: SoundInv input eg} {uf': UnionFind} (S: UFStep I uf')
    {z: AppliedId} (hz: Valid eg z) : Proof input (I.inst z) (S.I'.inst (uf'.find z)) :=
  (S.ext.inst_eq hz) ▸ sound_find (eg := { eg with uf := uf' }) S.I' S.wf z (S.mono z hz)

/-! ## `shrink_directed` -/

structure DirectedResult {eg: SlottedEGraph} (I: SoundInv input eg) (x y: AppliedId) (uf': UnionFind)
    (x' y': AppliedId) : Type extends ShrinkResult I x uf' x' where
  valid_y : Valid { eg with uf := uf' } y'
  proof_y : Proof input (I.inst y) (I'.inst y')

def sound_shrink_directed {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x y: AppliedId}
    (hx: Valid eg x) (hy: Valid eg y) (p: Proof input (I.inst x) (I.inst y))
    {uf': UnionFind} {x' y': AppliedId} (h: eg.uf.shrink_directed x y = some (uf', x', y')) :
    DirectedResult I x y uf' x' y' :=
  let y0 := eg.uf.find y
  have hy0 : Valid eg y0 := valid_find hwf y hy
  have hT : Irr input (I.inst y0) y0.args := irr_inst hy0.2.1 (I.irr hy0)
  let p' := Proof.Trans _ _ _ p (sound_find I hwf y hy)
  match hs : eg.uf.shrink x y0.args with
  | none => by simp [UnionFind.shrink_directed, y0, hs] at h
  | some (uf1, x1) =>
    have h' : uf1 = uf' ∧ x1 = x' ∧ uf1.find y0 = y' := by
      simp only [UnionFind.shrink_directed, y0] at h hs
      rw [hs] at h
      simpa using h
    let R := sound_shrink I hwf hx hT p' hs
    by
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact { toShrinkResult := R
              valid_y := valid_find R.wf y0 (R.mono y0 hy0)
              proof_y := Proof.Trans _ _ _ (sound_find I hwf y hy) (R.refind hy0) }

theorem shrink_directed_none {uf: UnionFind} {x y: AppliedId} (h: uf.shrink_directed x y = none) :
    ∀ s ∈ (uf.find x).args, s ∈ (uf.find y).args := by
  simp only [UnionFind.shrink_directed] at h
  split at h
  · simp at h
  · rename_i hs
    rw [shrink_eq] at hs
    split at hs
    · rename_i he
      intro s hs'
      simp [List.isEmpty_iff] at he
      exact he s hs'
    · simp at hs

/-! ## `shrink_union` -/

structure SUResult {eg: SlottedEGraph} (I: SoundInv input eg) (x y: AppliedId) (shrunk: Bool)
    (res: UnionFind × AppliedId × AppliedId × Bool) : Type extends UFStep I res.1 where
  vx : Valid { eg with uf := res.1 } res.2.1
  vy : Valid { eg with uf := res.1 } res.2.2.1
  px : Proof input (I.inst x) (I'.inst res.2.1)
  py : Proof input (I.inst y) (I'.inst res.2.2.1)
  lx : SlottedEGraph.is_leader { eg with uf := res.1 } res.2.1.id
  ly : SlottedEGraph.is_leader { eg with uf := res.1 } res.2.2.1.id
  sub1 : ∀ s ∈ res.2.1.args, s ∈ res.2.2.1.args
  sub2 : ∀ s ∈ res.2.2.1.args, s ∈ res.2.1.args
  meas : (res.1 = eg.uf ∧ res.2.2.2 = shrunk) ∨ (MLt (μ { eg with uf := res.1 }) (μ eg) ∧ res.2.2.2 = true)

theorem shrink_union_eq (uf: UnionFind) (x y: AppliedId) (shrunk: Bool) :
    uf.shrink_union x y shrunk =
      match uf.shrink_directed x y with
      | some (uf, x, y) => uf.shrink_union x y true
      | none =>
      match uf.shrink_directed y x with
      | some (uf, y, x) => uf.shrink_union x y true
      | none => (uf, uf.find x, uf.find y, shrunk) := by
  rw [UnionFind.shrink_union.eq_1]; rfl

-- Lifts the result of the recursive call over a shrinking step.
def SUResult.lift {eg: SlottedEGraph} {I: SoundInv input eg} (hwf: WF eg) {x y: AppliedId} {uf1: UnionFind}
    {x1 y1: AppliedId} (S: UFStep I uf1)
    (qx: Proof input (I.inst x) (S.I'.inst x1)) (qy: Proof input (I.inst y) (S.I'.inst y1))
    (lt: MLt (μ { eg with uf := uf1 }) (μ eg)) {shrunk: Bool} {res: UnionFind × AppliedId × AppliedId × Bool}
    (R: SUResult (eg := { eg with uf := uf1 }) S.I' x1 y1 true res) : SUResult I x y shrunk res where
  toUFStep := S.trans hwf R.toUFStep
  vx := R.vx
  vy := R.vy
  px := Proof.Trans _ _ _ qx R.px
  py := Proof.Trans _ _ _ qy R.py
  lx := R.lx
  ly := R.ly
  sub1 := R.sub1
  sub2 := R.sub2
  meas := by
    right
    rcases R.meas with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, h2⟩
      have : ({ eg with uf := res.1 } : SlottedEGraph) = { eg with uf := uf1 } := by rw [h1]
      rw [this]; exact lt
    · exact ⟨h1.trans lt, h2⟩

def sound_shrink_union {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x y: AppliedId}
    (hx: Valid eg x) (hy: Valid eg y) (p: Proof input (I.inst x) (I.inst y)) (shrunk: Bool) :
    SUResult I x y shrunk (eg.uf.shrink_union x y shrunk) :=
  match h1 : eg.uf.shrink_directed x y with
  | some (uf1, x1, y1) =>
    let D := sound_shrink_directed I hwf hx hy p h1
    let q := Proof.Trans _ _ _ (Proof.Sym _ _ D.proof) (Proof.Trans _ _ _ p D.proof_y)
    let R := sound_shrink_union (eg := { eg with uf := uf1 }) D.I' D.wf D.valid D.valid_y q true
    by
      rw [shrink_union_eq, h1]
      exact SUResult.lift hwf D.toUFStep D.proof D.proof_y D.lt R
  | none =>
    match h2 : eg.uf.shrink_directed y x with
    | some (uf1, y1, x1) =>
      let D := sound_shrink_directed I hwf hy hx (Proof.Sym _ _ p) h2
      let q := Proof.Trans _ _ _ (Proof.Sym _ _ D.proof_y) (Proof.Trans _ _ _ p D.proof)
      let R := sound_shrink_union (eg := { eg with uf := uf1 }) D.I' D.wf D.valid_y D.valid q true
      by
        rw [shrink_union_eq, h1, h2]
        exact SUResult.lift hwf D.toUFStep D.proof_y D.proof D.lt R
    | none => by
      rw [shrink_union_eq, h1, h2]
      exact { toUFStep := UFStep.refl I hwf
              vx := valid_find hwf x hx
              vy := valid_find hwf y hy
              px := sound_find I hwf x hx
              py := sound_find I hwf y hy
              lx := find_leader hwf x hx
              ly := find_leader hwf y hy
              sub1 := shrink_directed_none h1
              sub2 := shrink_directed_none h2
              meas := Or.inl ⟨rfl, rfl⟩ }
termination_by μ eg
decreasing_by
  · exact MLt.lex D.lt
  · exact MLt.lex D.lt

end Slotted
