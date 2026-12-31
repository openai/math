module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Elastic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost
public import OAI.NumberTheory.Langlands.ED.Scalar.AmbientSkew
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Arithmetic input to the four-term optimization

An ambient height space `s.H`, and a Hilbert representation `V`
(perhaps from a different arithmetic). We have

* a parade with score given by a list `u` in `V`;
* a definite family in the ambient arithmetic;
* a slot pairing for this configuration, where the horizontal
  vectors in the pairing are supplied by a list `v` in `V`.

The arithmetic inequality we need only concerns this situation.
It is used twice, in Bessel and in saturation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace NNReal

attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {R : Arith} {P : PrimePlaces R} {t : Tape P L}

structure Stage [Division] (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    {d e : Type} [Fintype d] [Fintype e]
    (V : HilbRep (TimeGroup G))
    (u : (d → ℂ) →ₗ[ℂ] V) (v : (e → ℂ) →ₗ[ℂ] V)
    (F : Parade P L G d) (A : Diagram e R.B) : Prop where
  parade : F.Valid l m s
  shift : F.shift = score u
  horizontal : s.Horizontal A
  firm (W) : Bundle.Firm (R := R) (A W) (score (s.vec A) W)
  pay (w) {g : Profile G} (hg : l.SlotOK 0 g) (hp : 0 < g.mass)
      (x : d → GaussRat) (y : e → GaussRat) :
    let X := GaussRat.toComplex ∘ x
    let Y := GaussRat.toComplex ∘ y
    g.mass * ⟪s.vec (F.slot w g) X, s.vec A Y⟫_ℝ = ⟪g.mean V (u X), v Y⟫_ℝ

structure SharpTest [Division] (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R) : Prop where
  elastic {d : Type} [Fintype d] (V : HilbRep (TimeGroup G))
      (u : (d → ℂ) →ₗ[ℂ] V) {F : Parade P L G d} (hf : F.Valid l m s) (hu : F.shift = score u)
      {w} (hw : 0 < w) :
    Elastic u (s.vomega (F.domain w) (F.T w))
  small {d e : Type} [Fintype d] [Fintype e]
      {V : HilbRep (TimeGroup G)}
      {u : (d → ℂ) →ₗ[ℂ] V} {v : (e → ℂ) →ₗ[ℂ] V}
      {F : Parade P L G d} {A : Diagram e R.B} (h : Stage l m s V u v F A)
      {w} {f : Profile G} (hf : l.RegularLSC f) (hw : f.mass < w)
      {ι : Type} [Fintype ι] (x : ι → d → GaussRat) (y : ι → e → GaussRat) :
    let X i := GaussRat.toComplex ∘ x i
    let Y i := GaussRat.toComplex ∘ y i
    let a := coeffs u (s.vomega (F.domain w) (F.T w)) X
    0 ≤ l.slotCost f + 2 * (∑ i, ⟪f.mean V (u (X i)), v (Y i)⟫_ℝ) +
      four s.skew a (s.vec A ∘ Y)
  shrink {f : Profile G} (hf : l.RegularLSC f) {w} (hw : 0 < w) :
    ∃ c : ℝ≥0, 0 < (c : ℝ) ∧ l.RegularLSC (c • f) ∧ (c • f).mass < w ∧
      l.slotCost (c • f) = (c : ℝ)^2 * l.slotCost f

class StageAPI [Division] : Prop where
  sharp
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (h : l.RunSetup m) (hs : s.Valid) :
    SharpTest l m s

  fair
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      [R.Ambient]
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (h : l.UnitPhase m) (hs : s.Valid) :
    SharpTest l m s

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
