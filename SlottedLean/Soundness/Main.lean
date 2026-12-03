module

public import SlottedLean.Soundness.Lemmas

@[expose] public section

/-! Soundness of the term-level interface, assembled from the preservation lemmas. -/

namespace Slotted

variable {input: Input}

-- Adds `x` and `y`, and returns proofs relating them to their applied-ids in the resulting e-graph.
structure TwoTermsAdded {eg: SlottedEGraph} (I: SoundInv input eg) (x y: Term) : Type where
  I' : SoundInv input (add_term (add_term eg x).1 y).1
  wf : WF (add_term (add_term eg x).1 y).1
  hx : Valid (add_term (add_term eg x).1 y).1 (add_term eg x).2
  hy : Valid (add_term (add_term eg x).1 y).1 (add_term (add_term eg x).1 y).2
  px : Proof input x (I'.inst (add_term eg x).2)
  py : Proof input y (I'.inst (add_term (add_term eg x).1 y).2)

def sound_add_two_terms {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) (x y: Term) :
    TwoTermsAdded I x y :=
  let A := sound_add_term I hwf x
  let B := sound_add_term A.I' A.wf y
  { I' := B.I'
    wf := B.wf
    hx := B.mono _ A.valid
    hy := B.valid
    px := (B.ext.inst_eq A.valid).symm ▸ A.proof
    py := B.proof }

def sound_union_term {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x y: Term}
    (hxy: (x, y) ∈ input) : SoundInv input (union_term eg x y) ×' WF (union_term eg x y) :=
  let A := sound_add_two_terms I hwf x y
  let ax := (add_term eg x).2
  let ay := (add_term (add_term eg x).1 y).2
  -- `ax ~ x ~ y ~ ay`
  let p : Proof input (A.I'.inst ax) (A.I'.inst ay) :=
    Proof.Trans _ _ _ (Proof.Sym _ _ A.px) (Proof.Trans _ _ _ (Proof.Axiom x y hxy) A.py)
  sound_union_rebuild A.I' A.wf A.hx A.hy p

-- Soundness is preserved when adding the equations of `l`, which all come from `input`.
def sound_foldl_union_term (l: List Equation) (hl: ∀ e ∈ l, e ∈ input) {eg: SlottedEGraph}
    (I: SoundInv input eg) (hwf: WF eg) :
    SoundInv input (l.foldl (fun eg (x, y) => union_term eg x y) eg) ×'
      WF (l.foldl (fun eg (x, y) => union_term eg x y) eg) :=
  match l with
  | [] => ⟨I, hwf⟩
  | (x, y) :: l =>
    let r := sound_union_term I hwf (hl (x, y) List.mem_cons_self)
    sound_foldl_union_term l (fun e he => hl e (List.mem_cons_of_mem _ he)) r.1 r.2

def sound_equate_all (input: Input) : SoundInv input (equate_all input) ×' WF (equate_all input) :=
  sound_foldl_union_term input (fun _ he => he) sound_empty wf_empty

def term_is_eq_sound {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) {x y: Term}
    (h: term_is_eq eg x y = true) : Proof input x y :=
  let A := sound_add_two_terms I hwf x y
  let p := sound_is_eq A.I' A.wf A.hx A.hy h
  -- `x ~ ax ~ ay ~ y`
  Proof.Trans _ _ _ A.px (Proof.Trans _ _ _ p (Proof.Sym _ _ A.py))

end Slotted
