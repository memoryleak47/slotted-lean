module

public import SlottedLean.Soundness.RebuildHC

@[expose] public section

/-! Soundness of `union_all` and `rebuild`. -/

namespace Slotted

variable {input: Input}

-- Everything we know after transforming `eg` into `eg'`.
structure GStep {eg: SlottedEGraph} (I: SoundInv input eg) (eg': SlottedEGraph) : Type where
  I' : SoundInv input eg'
  ext : I.Extends I'
  wf : WF eg'
  mono : ∀ x, Valid eg x → Valid eg' x

/-! ## `union_all` -/

def ua_step (st: SlottedEGraph × Bool) (e: AppliedId × AppliedId) : SlottedEGraph × Bool :=
  ((union st.1 e.1 e.2).1, st.2 || (union st.1 e.1 e.2).2)

theorem union_all_eq (eg: SlottedEGraph) (unions: List (AppliedId × AppliedId)) :
    union_all eg unions = unions.foldl ua_step (eg, false) := rfl

structure UAInv {eg: SlottedEGraph} (I: SoundInv input eg) (st: SlottedEGraph × Bool) : Type extends GStep I st.1 where
  le : MLe (μ st.1) (μ eg)
  lt : st.2 = true → MLt (μ st.1) (μ eg)

def ua_fold {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {L0: List (AppliedId × AppliedId)}
    (lv: ∀ e ∈ L0, Valid eg e.1 ∧ Valid eg e.2) (lp: ∀ e ∈ L0, Proof input (I.inst e.1) (I.inst e.2)) :
    (L: List (AppliedId × AppliedId)) → (∀ e ∈ L, e ∈ L0) → {st: SlottedEGraph × Bool} → UAInv I st →
    UAInv I (L.foldl ua_step st)
  | [], _, _, S => S
  | e :: L, hL, st, S =>
    have he := hL e List.mem_cons_self
    have hx := S.mono _ (lv e he).1
    have hy := S.mono _ (lv e he).2
    let p : Proof input (S.I'.inst e.1) (S.I'.inst e.2) := by
      rw [S.ext.inst_eq (lv e he).1, S.ext.inst_eq (lv e he).2]; exact lp e he
    let U := sound_union S.I' S.wf hx hy p
    let S' : UAInv I (ua_step st e) :=
      { I' := U.I'
        ext := S.ext.trans U.ext (num_classes_mono S.mono hwf)
        wf := U.wf
        mono := fun x h => U.mono x (S.mono x h)
        le := by
          rcases U.meas with ⟨_, h1⟩ | ⟨_, h1⟩
          · show MLe (μ { st.1 with uf := (st.1.uf.union e.1 e.2).1 }) (μ eg)
            rw [h1]; exact S.le
          · exact Or.inr (h1.trans_le S.le)
        lt := by
          intro hd
          rcases U.meas with ⟨h0, h1⟩ | ⟨_, h1⟩
          · show MLt (μ { st.1 with uf := (st.1.uf.union e.1 e.2).1 }) (μ eg)
            rw [h1]
            apply S.lt
            simpa [ua_step, union, h0] using hd
          · exact h1.trans_le S.le }
    ua_fold I hwf lv lp L (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) S'

/-! ## `rebuild` -/

def rb_finish (r: SlottedEGraph × Bool) : SlottedEGraph :=
  if r.2 = true then rebuild (rebuild_hashcons r.1).1 (rebuild_hashcons r.1).2 else r.1

theorem rebuild_eq (eg: SlottedEGraph) (fu: List (AppliedId × AppliedId)) :
    rebuild eg fu = rb_finish (union_all eg fu) := by
  rw [rebuild.eq_1]
  rfl

def sound_rebuild {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) (fu: List (AppliedId × AppliedId))
    (fv: ∀ e ∈ fu, Valid eg e.1 ∧ Valid eg e.2) (fp: ∀ e ∈ fu, Proof input (I.inst e.1) (I.inst e.2)) :
    GStep I (rebuild eg fu) :=
  let r := union_all eg fu
  let U : UAInv I r := by
    show UAInv I (fu.foldl ua_step (eg, false))
    exact ua_fold I hwf fv fp fu (fun _ h => h)
      { I' := I, ext := fun _ _ => rfl, wf := hwf, mono := fun _ h => h, le := Or.inl rfl
        lt := fun h => absurd h (by simp) }
  have hle := num_classes_mono U.mono hwf
  if hd : r.2 = true then
    let H := sound_rebuild_hashcons U.I' U.wf [] (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    let R := sound_rebuild H.I' H.wf (rebuild_hashcons r.1).2 H.fv H.fp
    by
      rw [rebuild_eq]
      show GStep I (rb_finish r)
      unfold rb_finish
      rw [ite_eq_left hd]
      exact { I' := R.I'
              ext := (U.ext.trans H.ext hle).trans R.ext (le_trans hle (num_classes_mono H.mono U.wf))
              wf := R.wf
              mono := fun x h => R.mono x (H.mono x (U.mono x h)) }
  else by
    rw [rebuild_eq]
    show GStep I (rb_finish r)
    unfold rb_finish
    rw [ite_eq_right hd]
    exact U.toGStep
termination_by μ eg
decreasing_by exact MLt.lex (H.le.trans_lt (U.lt hd))

def sound_union_rebuild' {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x y: AppliedId}
    (hx: Valid eg x) (hy: Valid eg y) (p: Proof input (I.inst x) (I.inst y)) : GStep I (union_rebuild eg x y) :=
  sound_rebuild I hwf [(x, y)]
    (fun e he => by rw [List.mem_singleton.mp he]; exact ⟨hx, hy⟩)
    (fun e he => by
      have := List.mem_singleton.mp he
      subst this
      exact p)

end Slotted
