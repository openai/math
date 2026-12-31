module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.WaveTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost
public import OAI.NumberTheory.Langlands.HilbRep.HilbertAPI
public import OAI.NumberTheory.Langlands.ED.Scalar.AmbientSkew
public import OAI.NumberTheory.Langlands.HilbRep.Mode
public import OAI.NumberTheory.Langlands.TimeMode.ModeDual
public import OAI.NumberTheory.Langlands.TimeMode.ModeCost
public import OAI.NumberTheory.Langlands.Schatten.Basic

/-!
# Spectrum of a Lie level

API: fc:alignment:real-thm, fc:alignment:exact, fc:ht:complex.
The complex Hilbert sum is expressed as a `TimeDecomp`. The existence part is
given in `Wave.Realizes`. Here the prescribed-multiplicity formula is stated
directly on any such decomposition, in the modeMeasure normalization.
-/

public section

namespace OAI.NumberTheory.Langlands

open FundamentalCurve

open ArithmeticIntersections ED Module TopologicalSpace Schatten

/-- The type is defined over ℝ (the representation admits a conjugate-linear
intertwining involution). -/
@[expose] def TimeMode.DefinedOverReal {G : Type*} [Group G] [TopologicalSpace G]
    (p : TimeMode G) : Prop :=
  ∃ c : p.Space ≃ₗ⋆[ℂ] p.Space, Function.Involutive c ∧ ∀ z, Function.Commute c (p.act z)

namespace FundamentalCurve

variable [Division] {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]

attribute [local instance] InnerProductSpace.complexToReal

/-- Spectral conclusions, and waves for saturation of tape pairings on pairs of modes. -/
structure MotionSpectrum (m : PrimeMotion P G) (s : Scalar R) (close : Bool) : Prop where
  height : m.height s false = m.height s true
  realizes : letI := m.toWave; Wave.Realizes (m.heightRep s close)
  mult (d : (m.heightRep s close).TimeDecomp) (p : TimeMode G) :
    p.predicted (modeMeasure m.retainedᶜ m.law) = d.mult p
  even (d : (m.heightRep s close).TimeDecomp) {p : TimeMode G} :
    p.DefinedOverReal → Even (d.mult p)
  energy (f : Profile G) :
    eHsNorm ((f.mean (m.heightRep s close)).restrictScalars ℝ) ^ 2 =
      4 * spectralEnergy (modeMeasure m.retainedᶜ m.law) (fun z => f.signal z)
  separable : SeparableSpace (m.height s close)
  quaternion : ∃ Q : QuatStr (m.height s close),
    s.skew.Fits (m.height s close).subtypeₗᵢ Q ∧
    ∀ z x, Q.J ((m.heightRep s close).ρ z x) = (m.heightRep s close).ρ z (Q.J x)
  pair_finrank (p : TimeMode G) :
    (finrank ℝ ↥((m.heightRep s close).mode p ⊔ (m.heightRep s close).mode p.dual) : ℝ) =
      4 * p.cost (modeMeasure m.retainedᶜ m.law)
  hasWaves {L : ℝ} {t : Tape P L} {l : t.Label G} (hl : l.RunSetup m)
      (p : TimeMode G) {ι : Type} [Fintype ι]
      (hc : Fintype.card ι =
        finrank ℝ ↥((m.heightRep s close).mode p ⊔ (m.heightRep s close).mode p.dual))
      {e : ι → m.height s close}
      (he : ∀ i, e i ∈ ((m.heightRep s close).mode p ⊔ (m.heightRep s close).mode p.dual :
        Submodule ℂ (m.height s close))) :
    (m.heightRep s close).HasWaves l.RegularLSC l.slotCost e

theorem MotionSpectrum.hasWaves_basis {m : PrimeMotion P G} {s : Scalar R} {close : Bool}
    (h : MotionSpectrum m s close)
    {L : ℝ} {t : Tape P L} {l : t.Label G} (hl : l.RunSetup m)
    (p : TimeMode G) {ι : Type} [Fintype ι]
    (e : OrthonormalBasis ι ℝ
      ↥((m.heightRep s close).mode p ⊔ (m.heightRep s close).mode p.dual)) :
    (m.heightRep s close).HasWaves l.RegularLSC l.slotCost (fun i => (e i).val) :=
  h.hasWaves hl p (finrank_eq_card_basis e.toBasis).symm (fun i => (e i).property)

/-- Spectral conclusions at every Lie level. -/
class HaveMotionSpectrum : Prop where
  spectrum {B : Base} [B.Valid] [B.R.NeutralTensor]
      {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
      [MeasurableSpace G] [BorelSpace G]
      {m : PrimeMotion B.P G} (hm : m.IsLevel) (close : Bool) :
    MotionSpectrum m B.scalar close

end FundamentalCurve

theorem ArithmeticIntersections.PrimeMotion.IsLevel.motionSpectrum [Division] [HaveMotionSpectrum]
    {B : Base} [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    {m : PrimeMotion B.P G} (hm : m.IsLevel) (close : Bool) :
    MotionSpectrum m B.scalar close :=
  HaveMotionSpectrum.spectrum hm close

end OAI.NumberTheory.Langlands
