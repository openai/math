module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade
public import OAI.NumberTheory.Langlands.Profile.Mean

/-!
# At an EC level, renewal with fixed height vectors

Paper 2, `fc:alignment:fixed-renew`. Includes also

* approximants with nonnegative slopes after centering at any chosen width;
* a definite witness in the ambient category;
* equality of the height subspaces before/after completing forms.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED
open Filter Topology
open scoped InnerProductSpace

variable [Division]
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable [R.NeutralTensor]

/-- A parade realizing a list of vectors. -/
structure Parade.Realizes {d : Type} [Fintype d]
    (F : Parade P L G d) (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    {close : Bool} (v : (d → ℂ) →ₗ[ℂ] m.height s close) : Prop
    extends F.Valid l m s where
  shift_eq : F.shift = ED.score v
  vec (w) {f} (hf : l.SlotOK 0 f) (hp : 0 < f.mass) (x) :
    (f.mass : ℂ) • s.vec (F.slot w f) x =
      (show m.height s close from f.mean (m.heightRep s close) (v x)).val

/-- Slot approximation at the identity, in units normalized to rank one.
`U` designates the width centered at slope zero. -/
structure Approximates {d : Type} [Fintype d]
    (m : PrimeMotion P G) (s : Scalar R)
    (close : Bool) (A : ℕ → Diagram d (m.horiz close).R.B) (U : Width d)
    (v : (d → ℂ) →ₗ[ℂ] s.H) : Prop where
  horizontal (n) : (m.scalar s close).Horizontal (A n)
  rank (n W) : brank (A n W) = 1
  nonneg (n) : Bundle.dNeg (R := (m.horiz close).R) (A n U) 0 = 0
  peaks (W) : Peaks (R := (m.horiz close).R) atTop (fun n => A n W)
    (fun _ => score v W - score v U)
  vec (x) : Tendsto (fun n =>
    s.vec ((A n).post (m.horiz close).realize.bundleAF) x) atTop (𝓝 (v x))
  gram (x y) : Tendsto (fun n => ED.gram (A n) x y) atTop (𝓝 ⟪v y, v x⟫_ℂ)

/-- Fixed renewal claims. -/
structure FixedClaims (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R) : Prop where
  height : m.height s false = m.height s true
  parade {close : Bool} {d : Type} [Fintype d]
      (v : (d → ℂ) →ₗ[ℂ] m.height s close) :
    ∃ F : Parade P L G d, F.Realizes l m s v
  approximates (close : Bool) {d : Type} [Fintype d] (U : Width d)
      (v : (d → ℂ) →ₗ[ℂ] s.H) (hv : ∀ x, v x ∈ m.height s close) :
    ∃ A, Approximates m s close A U v
  ambient (close : Bool) {d : Type} [Fintype d]
      (v : (d → ℂ) →ₗ[ℂ] s.H) (hv : ∀ x, v x ∈ m.height s close) :
    ∃ A, s.Horizontal A ∧ s.vec A = v ∧
      ∀ W, Bundle.Firm (R := R) (A W) (score v W)

class FixedAPI [Division] : Prop where
  claims {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G] {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (ec : ∃ Λ, R.EC Λ) (h : l.RunSetup m) (hs : s.Valid) :
    FixedClaims l m s

end OAI.NumberTheory.Langlands.FundamentalCurve
