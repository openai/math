module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Marks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.Solo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.ArcTone
public import OAI.NumberTheory.Langlands.FundamentalCurve.RecoveryTicket

/-!
# Positioning recovery candidates

Across an arbitrary field relabeling and elliptic Tune, recovery
credentials transport for the *same* harmonic representation.
The witness after a rewrite is just Tune.solo, giving the desired
identification of forms as well under the field change and elliptic-model
identification.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Forms Product HeckeLFunctions.Lift Recovery



namespace Tower.Level

/-- Credentials for the unary-stack Arc comparisons at any level. -/
theorem permit_of_x [HaveCurve] [HaveReadback]
    {B : Base} [B.Valid] [B.R.NeutralTensor]
    [Points B.k] [Setup.HaveCalipers B.k] [HaveOmega B.k]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (L : T.Level) {H : Harmonic L.ground.K} {o} (x : L.XSolo H o) :
    Permit L.xDeck L.onStack H o L.divDeg :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    @stackUnary _ _ _ _ L (by infer_instance) _, x⟩

end Tower.Level

namespace Recovery

variable {l : Type} [Field l] [Points l]
  {G : Ground} [G.Places] {D : Display l} {S : Deck D G.Z}
  {M : Marks G.Pt D} {V : Harmonic G.K} {o : G.Retained} {d : Product.Div G →ₗ[ℝ] ℝ}

theorem Pass.permit [GalCompact G.K] [Stabilizers G.K] (h : Pass S M V o d) :
    Permit S M V o d :=
  letI := h.continuous
  ⟨h.read, h.cal, h.omega, h.site, h.orbits, h.candidate.marks, h.solo⟩


variable {k : Type} [Field k] [Points k]
  [HaveComponent l] [HaveComponent k] [HaveOmega k] [Setup.HaveCalipers k]
  {e : Retag k l} {neg : Bool}

theorem Permit.position (h : Permit S M V o d) (t : Retune.Tune e neg) :
    Permit (e.deck S) (e.marks M) V o d := by
  let := h.continuous
  let := h.site
  let := h.omega
  refine ⟨h.read, inferInstance, inferInstance, inferInstance, h.orbits,
    ⟨e.marks_classifies M h.unary.toClassifies, e.marks_spectrum h.unary.spectrum⟩, ?_⟩
  rw [e.positioned_notes h.unary.toFracs]
  obtain ⟨_,s⟩ := h.solo
  exact ⟨_, t.solo s⟩

theorem Pass.position [GalCompact G.K] [Stabilizers G.K]
    (h : Pass S M V o d) (t : Retune.Tune e neg) :
    Pass (e.deck S) (e.marks M) V o d :=
  letI := h.continuous
  letI := h.site
  ⟨h.read, inferInstance, inferInstance, inferInstance, h.orbits,
    e.candidate h.candidate, h.labels, h.stab, h.dist, (h.permit.position t).solo⟩

end Recovery

end OAI.NumberTheory.Langlands.FundamentalCurve
