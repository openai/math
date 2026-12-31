module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.StageBill
public import OAI.NumberTheory.Langlands.ED.Anomaly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Prices.Eligible
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeRates

/-! # The arithmetic sharp test -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace

variable [Division] [Division.Laws] [PencilExtension.{0}]

variable [AnomalyAPI]

private theorem elastic_of_vertical
    {d : Type} [Fintype d] {D : Set (Width d)}
    {R : Arith} [R.Coherent] {s : Scalar R} {A : Diagram d R.B}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : (d → ℂ) →ₗ[ℂ] E)
    (hs : s.Valid) (h : s.Vertical D A)
    (hu : ∀ x y, vgram D A x y = ⟪u y, u x⟫_ℂ) :
    Elastic u (s.vomega D A) where
  bilin := by
    refine ⟨LinearMap.mk₂ ℂ (s.vomega D A)
      (fun x z y => h.vomega_add hs x y z)
      (fun k x y => h.vomega_smul hs x y k) ?_ ?_, fun _ _ => rfl⟩
    · intro x y z
      rw [h.vomega_swap hs x y, h.vomega_swap hs x z, h.vomega_swap hs x, h.vomega_add hs, neg_add]
    · intro k x y
      rw [h.vomega_swap hs x y, h.vomega_swap hs x, h.vomega_smul hs, smul_eq_mul, mul_neg]
  bound x y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have b := (AnomalyAPI.tests hs).vBound h x y
    rw [hu, hu] at b
    exact b.trans_eq (congrArg₂ _ (inner_self_eq_norm_sq (𝕜 := ℂ) _)
      (inner_self_eq_norm_sq (𝕜 := ℂ) _))

variable [EvalSlopeAPI] [SetupPricesAPI] [RatesAPI]
variable [VH] [SkewAPI] [Arith.DeviationAPI]

private theorem sharp_test
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {L : ℝ}
    {R : Arith} {P : PrimePlaces R} {t : Tape P L}
    {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
    (setup : Fair l m) (hs : s.Valid) :
    SharpTest l m s := by
  let := setup.ambient
  constructor
  · intro d _ V u F h hu w hw
    have p := h.facts setup
    exact elastic_of_vertical u hs (p.vertical hw) (p.tape_gram_score hu hw)
  · intro d e _ _ V u v F A h w f hf hw ι _ x y
    have b := h.bound x y setup hs hf hw
    rw [h.tape_degree (h.parade.facts setup) hs (lt_of_le_of_lt f.mass_nonneg hw)] at b
    exact neg_le_iff_add_nonneg.mp b
  · intro f hf w hw
    exact setup.prices.shrink hf hw

public theorem StageAPI.of_bill : StageAPI where
  sharp h hs := sharp_test h.fair hs
  fair h hs := sharp_test ⟨h,inferInstance⟩ hs

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
