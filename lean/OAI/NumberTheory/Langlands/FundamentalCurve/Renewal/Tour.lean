module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalVerticalAPI
public import OAI.NumberTheory.Langlands.MeanRide
public import OAI.NumberTheory.Langlands.ED.Score
import OAI.NumberTheory.Langlands.ED.WidthReal
import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-!
# Generate a stage by vertical renewal

Here a `Tour` has a landing with vectors matching a given list in inner
product only, plus arbitrary translations pairing correctly against
the original landing. No recurrence needed yet; we will get this much
by pulsing the list and exploiting a *central* contracting shift.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Arith Filter Topology
attribute [local instance] InnerProductSpace.complexToReal

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {p : Passage U (fun _ => R) S} {f : Map R S}
variable {close : Bool}
variable {d : Type} [Fintype d]

/-- Conditions needed to pair against a tour. -/
structure TourTest (p : Passage U (fun _ => R) S) (s' : Scalar S)
    (V : HilbRep (TimeGroup G)) (v : (d → ℂ) →ₗ[ℂ] V)
    (D : Raise I m close d) (y : V) (y' : s'.H) : Prop where
  reference (x : d → GaussRat) :
    D.Reference p s' x y' (fun t => ⟪V.ride t (v (GaussRat.toComplex ∘ x)), y⟫_ℝ)

/-- A tour. -/
structure Tour (p : Passage U (fun _ => R) S) (s' : Scalar S)
    (V : HilbRep (TimeGroup G)) (v : (d → ℂ) →ₗ[ℂ] V)
    (D : Raise I m close d) (A : Diagram d S.B) : Prop where
  lands : Lands p D.twist A
  shift : D.r = score v
  firm (W) : Bundle.Firm (R := S) (A W) (D.r W)
  horizontal : s'.Horizontal A
  inner (x y) : ⟪s'.vec A x, s'.vec A y⟫_ℂ = ⟪v x, v y⟫_ℂ
  test (y : d → GaussRat) : TourTest p s' V v D
    (v (GaussRat.toComplex ∘ y)) (s'.vec A (GaussRat.toComplex ∘ y))

variable {V : HilbRep (TimeGroup G)} {v : (d → ℂ) →ₗ[ℂ] V}
variable {D : Raise I m close d} {A : Diagram d S.B}

section
omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]

theorem Tour.valid (h : Tour p s' V v D A) : D.Valid p s' :=
  ⟨by rw [h.shift]; simp [score], A, h.lands, h.horizontal, h.firm⟩

theorem Tour.score_vec (h : Tour p s' V v D A) :
    score (s'.vec A) = D.r := by
  classical
  rw [h.shift]
  funext W
  simp only [score, scoreC_apply, h.inner]

theorem Tour.norm (h : Tour p s' V v D A) (x) :
    ‖s'.vec A x‖ = ‖v x‖ := by
  have hh : ⟪s'.vec A x, s'.vec A x⟫_ℝ = ⟪v x, v x⟫_ℝ := congrArg Complex.re (h.inner x x)
  simp only [real_inner_self_eq_norm_sq] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

end

theorem TourTest.pay {y : V} {y' : s'.H} (h : TourTest p s' V v D y y')
    {F : Parade Q L G d} (hf : D.Renews p l' m' s' F)
    (w) {g : Profile G} (hg : l'.SlotOK 0 g) (hp : 0 < g.mass) (x) :
    g.mass * ⟪s'.vec (F.slot w g) x, y'⟫_ℝ = ⟪g.mean V (v x), y⟫_ℝ := by
  refine GaussRat.denseRange_row.induction_on x ?_ ?_
  · exact isClosed_eq
      (continuous_const.mul ((s'.vec _).continuous_of_finiteDimensional.inner continuous_const))
      (((g.mean V).continuous.comp v.continuous_of_finiteDimensional).inner continuous_const)
  intro r
  exact (hf.mixed (h.reference r) w hg hp).trans
    (g.mean_pair V _ (.id ℂ _) y).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
