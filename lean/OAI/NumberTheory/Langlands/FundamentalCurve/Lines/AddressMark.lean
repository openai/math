module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Address
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberTrace

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShadowVAdd

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Scalar masks amount to window markers by evaluation depth
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Lines

open ArithmeticIntersections Arith

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  {R : Arith} (L : Lines G R)
  {U : Profile.Cell G} {hU : 0 < U.size}

@[expose] def mask (p : Profile G) (A : R.Bundle) : Sb A.obj :=
  A.shadow (L.negative p +ᵥ A.form)

section

variable [R.TraceKit]

theorem trace_mask (h : L.Address U hU) (ζ : (L.box U hU).Eval) (p : Profile G)
    (A : R.Bundle) (t : ℝ) :
    ζ.trace (L.mask p A).quot t = A.rank * min (max t 0) (L.depth ζ p) :=
  calc
    _ = _ := ζ.trace_iso (A.quotShadowVAdd (L.negative_le p)) t
    _ = _ := ζ.trace_tensor_bundle A (L.sheet p) t
    _ = _ := by rw [h.trace]

theorem Q_mask [RankQuotients.{0}] (h : L.Address U hU) (ζ : (L.box U hU).Eval)
    (a b : ℝ) (p : Profile G) (A : R.B) :
    ζ.Q a b (((L.box U hU).reduce a b).sub (L.mask p A)) =
      ζ.mark a b (L.depth ζ p) A :=
  ζ.face_eq_mark a b (show 0 ≤ L.depth ζ p from ENNReal.toReal_nonneg)
    (L.trace_mask h ζ p A)

end

open _root_.MeasureTheory TimeGroup

theorem Address.integral {L : Lines G R} (h : L.Address U hU)
    {f : TimeGroup G → ℝ} (hf : AEMeasurable f ((kappa G).restrict U)) :
    U.size * ∫ ζ, f (L.addr ζ) ∂(L.box U hU).law =
      ∫ z in (U : Set _), f z ∂kappa G := by
  rw [← h.map] at hf ⊢
  rw [integral_map h.continuous.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hU.le]

theorem Address.deg {L : Lines G R} (h : L.Address U hU)
    {f : TimeGroup G → ℝ} (hf : AEMeasurable f ((kappa G).restrict U))
    {X : R.C} (hX : (L.box U hU).IsLocal X)
    (he : ∀ᵐ ζ ∂(L.box U hU).law, ζ.len X = f (L.addr ζ)) :
    R.deg X = ∫ z in (U : Set _), f z ∂kappa G := by
  rw [← h.integral hf, ← integral_congr_ae he, (L.box ..).integral_len hX]
  unfold Place.len
  rw [L.weight_box, mul_div_cancel₀ _ hU.ne']

end OAI.NumberTheory.Langlands.FundamentalCurve.Lines
