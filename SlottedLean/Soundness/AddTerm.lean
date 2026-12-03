module

public import SlottedLean.Soundness.AddNode

@[expose] public section

/-! Soundness of `add_term`. -/

namespace Slotted

variable {input: Input}

theorem num_classes_mono {eg eg': SlottedEGraph} (h: ∀ x, Valid eg x → Valid eg' x)
    (_hwf: WF eg) : eg.num_classes ≤ eg'.num_classes := by
  rcases Nat.eq_zero_or_pos eg.num_classes with h0 | h0
  · omega
  · -- the last e-class of `eg` stays valid.
    have hv : Valid eg ⟨eg.num_classes - 1, List.range (eg.arity (eg.num_classes - 1))⟩ :=
      ⟨show eg.num_classes - 1 < eg.num_classes by omega, List.nodup_range, by simp⟩
    have : eg.num_classes - 1 < eg'.num_classes := (h _ hv).1
    omega

theorem SoundInv.Extends.trans {eg1 eg2 eg3: SlottedEGraph} {I1: SoundInv input eg1} {I2: SoundInv input eg2}
    {I3: SoundInv input eg3} (h12: I1.Extends I2) (h23: I2.Extends I3) (hle: eg1.num_classes ≤ eg2.num_classes) :
    I1.Extends I3 := fun i hi => (h23 i (Nat.lt_of_lt_of_le hi hle)).trans (h12 i hi)

-- Everything we know after adding a term.
structure TermResult {eg: SlottedEGraph} (I: SoundInv input eg) (t: Term) (res: SlottedEGraph × AppliedId) : Type where
  I' : SoundInv input res.1
  ext : I.Extends I'
  wf : WF res.1
  valid : Valid res.1 res.2
  mono : ∀ x, Valid eg x → Valid res.1 x
  proof : Proof input t (I'.inst res.2)

structure TermsResult {eg: SlottedEGraph} (I: SoundInv input eg) (ts: List Term) (res: SlottedEGraph × List AppliedId) :
    Type where
  I' : SoundInv input res.1
  ext : I.Extends I'
  wf : WF res.1
  valid : ∀ c ∈ res.2, Valid res.1 c
  mono : ∀ x, Valid eg x → Valid res.1 x
  proofs : ProofList input ts (res.2.map fun x => inst (I'.rep x.id) x.args)

-- Transports proofs about valid applied-ids to an extended invariant.
def transport_list {eg eg': SlottedEGraph} {I: SoundInv input eg} {I': SoundInv input eg'} (h: I.Extends I') :
    {ts: List Term} → (xs: List AppliedId) → (∀ c ∈ xs, Valid eg c) →
    ProofList input ts (xs.map fun x => inst (I.rep x.id) x.args) →
    ProofList input ts (xs.map fun x => inst (I'.rep x.id) x.args)
  | [], [], _, ProofList.nil => ProofList.nil
  | _ :: _, x :: xs, hv, ProofList.cons p ps =>
    ProofList.cons (by
        beta_reduce
        rw [show inst (I'.rep x.id) x.args = inst (I.rep x.id) x.args from h.inst_eq (hv x List.mem_cons_self)]
        exact p)
      (transport_list h xs (fun c hc => hv c (List.mem_cons_of_mem _ hc)) ps)

-- Combines adding the children with adding the e-node itself.
def node_step {eg eg1: SlottedEGraph} {I: SoundInv input eg} {I1: SoundInv input eg1} (hwf: WF eg)
    (ext1: I.Extends I1) (mono1: ∀ x, Valid eg x → Valid eg1 x) {n: Node} (N: NodeResult I1 n (add_node eg1 n))
    {t: Term} (p: Proof input t (node_term I1.rep n)) : TermResult I t (add_node eg1 n) :=
  { I' := N.I'
    ext := ext1.trans N.ext (num_classes_mono mono1 hwf)
    wf := N.wf
    valid := N.valid
    mono := fun x hx => N.mono x (mono1 x hx)
    proof := Proof.Trans _ _ _ p N.proof }

mutual
def sound_add_term {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) : (t: Term) → TermResult I t (add_term eg t)
  | Term.Var v =>
    node_step hwf (fun _ _ => rfl) (fun _ h => h)
      (sound_add_node I hwf (Node.Var v) (by simp [NodeValid, Node.children])) (Proof.Refl _)
  | Term.Bind v t' =>
    let A := sound_add_term I hwf t'
    node_step hwf A.ext A.mono
      (sound_add_node A.I' A.wf (Node.Bind v (add_term eg t').2) (by simpa [NodeValid, Node.children] using A.valid))
      (Proof.CongBind _ _ _ A.proof)
  | Term.App f cs =>
    let A := sound_add_terms I hwf cs
    node_step hwf A.ext A.mono
      (sound_add_node A.I' A.wf (Node.App f (add_terms eg cs).2) A.valid)
      (Proof.CongApp f A.proofs)

def sound_add_terms {eg: SlottedEGraph} (I: SoundInv input eg) (hwf: WF eg) :
    (ts: List Term) → TermsResult I ts (add_terms eg ts)
  | [] =>
    { I' := I, ext := fun _ _ => rfl, wf := hwf, valid := by simp [add_terms], mono := fun _ h => h,
      proofs := ProofList.nil }
  | t :: ts =>
    let A := sound_add_term I hwf t
    let B := sound_add_terms A.I' A.wf ts
    { I' := B.I'
      ext := A.ext.trans B.ext (num_classes_mono A.mono hwf)
      wf := B.wf
      valid := by
        intro c hc
        simp only [add_terms, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact B.mono _ A.valid
        · exact B.valid c hc
      mono := fun x hx => B.mono x (A.mono x hx)
      proofs := ProofList.cons (by
          beta_reduce
          rw [show inst (B.I'.rep (add_term eg t).2.id) (add_term eg t).2.args =
            inst (A.I'.rep (add_term eg t).2.id) (add_term eg t).2.args from B.ext.inst_eq A.valid]
          exact A.proof) B.proofs }
end

end Slotted
