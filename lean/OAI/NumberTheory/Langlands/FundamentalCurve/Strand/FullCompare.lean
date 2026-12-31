module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Compare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtendDense
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Splits
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Joins

/-! Intrinsic lengths also compare on all PP tests. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {B' : Base} [B'.R.NeutralTensor] {T' : Tower B'} {M : T'.Level}



open Watch

variable [SlopeTensor B.R] [SlopeTensor B'.R]
    [RankQuotients.{0}] [ChamberGrade] [EvalRank]
    [∀ v : B.R.Place, v.canSpec.Good] [∀ v : B'.R.Place, v.canSpec.Good]
    [RangeAPI] [L.H.IsDense] {D : Venue L} {E : Venue M}

lemma Agreement.trial {F : TFun L.H.C M.H.C} {φ : M.Pt ≃ₜ L.Pt}
    (a : Agreement D E F φ) (d : D.Laws)
    (i : Map L.H M.H) (hi : i.cT = F)
    {C : Ac} {V : C → Type} {I : Type} {X : C}
    (x s) (G : AF C L.H.B) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → Sb (L.H.gen (G Y))) (age : I → ℝ) :
    E.trialLen x s (G.seq i.bundleAF) t (fun j => i.g.sub (y j)) age =
      D.trialLen (φ x) s G t y age := by
  subst F
  simpa using d.pins.relay E i.toTMap i.rank_eq zero_lt_one (x := φ x) (y := x)
    (fun X t => by rw [one_mul,one_mul]; exact a.trace x X t) s G t y age

lemma fullCompare [HaveCompact] [HaveSpectrum]
    [B.Valid] [T.Valid] [B'.Valid] [T'.Valid] [SecondCountableTopology T.K]
    [L.H.Trimmed] [LengthComplete M.H.G] [HasWireExtensions.{0}] [ResolutionAPI false]
    {F : TFun L.H.C M.H.C} {z : L.Z ≃ₜ* M.Z}
    (h : Match F z) (d : D.Laws) (e : E.Laws) :
    ∃ φ, FullAgreement D E F φ := by
  obtain ⟨φ,a⟩ := compare h d e
  refine ⟨φ,a, extend_dense F h.equiv.exact h.we.bundle h.rank h.degree,
    fun i hi => a.trial d i hi, ?_⟩
  intros i hi _ _ _ x s t y age
  rw [Venue.wire_eq_trial]
  exact a.trial d i hi x s _ t _ age

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
