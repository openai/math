module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Stage
public import OAI.NumberTheory.Langlands.ED.LocalAPI
public import OAI.NumberTheory.Langlands.ED.VH.RenewalVH
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI
import OAI.NumberTheory.Langlands.ED.ScoreEuler
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic

/-! # The tape-Horizontal quadratic drop in a test -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace

namespace Stage

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {d e : Type} [Fintype d] [Fintype e]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {V : HilbRep (TimeGroup G)}
variable {u : (d → ℂ) →ₗ[ℂ] V} {v : (e → ℂ) →ₗ[ℂ] V}
variable {F : Parade P L G d} {A : Diagram e R.B}
variable (h : Stage l m s V u v F A)
include h

theorem rank (W) : brank (A W) = 1 := (h.firm W).rank

variable [R.Compatible]

theorem degree (W) : bdeg (A W) = score (s.vec A) W := (h.firm W).deg

theorem degree_zero : bdeg (A 0) = 0 :=
  (h.degree 0).trans (isScore_score _).zero

theorem gram_eq (x y) : gram A x y = ⟪s.vec A y, s.vec A x⟫_ℂ :=
  gram_of_score _ h.horizontal.pos 0 (fun W => by rw [h.degree W,h.rank]; ring) x y

theorem omega_eq [SkewAPI] (hs : s.Valid) (x y) :
    s.homega A x y = s.skew.omega (s.vec A x) (s.vec A y) := by
  have re : (⟪s.vec A x, s.vec A x⟫_ℂ).re = _ := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have e := SkewAPI.error hs h.horizontal x y
  rw [h.gram_eq x x, re, sub_self, zero_mul] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))))

theorem tape_degree [VH] [SkewAPI]
    (p : F.Facts l s) (hs : s.Valid) {w} (hw : 0 < w)
    {ι : Type} [Fintype ι] (x : ι → d → GaussRat) (y : ι → e → GaussRat) :
    let X i := GaussRat.toComplex ∘ x i
    let Y i := GaussRat.toComplex ∘ y i
    bdeg (s.prod (F.domain w) Set.univ (F.T w) A (∑ i, Width.offBlock (x i) (y i))) =
      -four s.skew (coeffs u (s.vomega (F.domain w) (F.T w)) X) (s.vec A ∘ Y) := by
  have vh := p.vertical hw
  have pos : 0 < brank (F.T w 0) := by rw [p.tape_rank vh.zero]; exact vh.zero
  dsimp only
  rw [VH.degree hs vh h.horizontal pos, four_coeffs]
  simp only [h.rank, h.degree_zero, mul_zero, one_mul, zero_sub,
    p.tape_gram_score h.shift hw, h.gram_eq, h.omega_eq hs, Function.comp_apply]

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
