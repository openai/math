module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeLiftAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Ballroom
public import OAI.NumberTheory.Langlands.RenewalNarrow

/-! # Packaging slot laws for renewal -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Filter Topology Arith

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {d : Type} [Fintype d]

/-- Combined data for a parade as used in slot calculations. -/
structure Guest (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (F : Parade P L G d) : Prop where
  valid : F.Valid l m s
  ball (c) : Ballroom m s c
  facts : F.Facts l s
  kit (c) : F.LiftKit m c l s
  nonneg {f} (hf : l.SlotOK 0 f) {w W} (hw : f.mass < w + F.shift W) :
    Bundle.dNeg (R := R) (F.slot w f W) 0 = 0

/-- Setting for vertical renewal and its fixed-point application. -/
structure Host (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R) : Prop where
  setup : l.RunSetup m
  valid : s.Valid
  ball (c) : Ballroom m s c
  tip : ∃ g, l.Tip g 1
  guest {d : Type} [Fintype d] {F : Parade P L G d} :
    F.Valid l m s → Guest l m s F

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
