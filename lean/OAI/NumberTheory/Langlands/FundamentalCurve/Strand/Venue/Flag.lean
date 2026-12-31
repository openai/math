module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.RollGap


@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}


def flag (V : Set L.Pt) (t : ℝ) : L.Pt → ℝ := V.indicator (fun _ => t)

lemma flag_cone {V : Set L.Pt} (hv : MeasurableSet V) (v : eta L V < ∞) {t : ℝ}
    (ht : 0 ≤ t) : InCone (eta L) (flag V t) :=
  ⟨fun x => indicator_nonneg (fun _ _ => ht) x,
    (integrable_indicator_iff hv).mpr (integrableOn_const v.ne)⟩

lemma flag_gap {U V : Set L.Pt} (hu : MeasurableSet U) (hv : MeasurableSet V)
    (v : eta L V < ∞) (h : U ⊆ V) {t : ℝ} (ht : 0 ≤ t) :
    rollGap (eta L) (flag V t) (flag U t) = (eta L).real V * t - (eta L).real U * t := by
  have i := (flag_cone hu ((measure_mono h).trans_lt v) ht).integrable
  have j := (flag_cone hv v ht).integrable
  have e : rollGap (eta L) (flag V t) (flag U t) =
      ∫ x, flag V t x - flag U t x ∂eta L :=
    integral_congr_ae (.of_forall fun x =>
      abs_of_nonneg (sub_nonneg.mpr (indicator_le_indicator_of_subset h (fun _ => ht) x)))
  rw [e,integral_sub j i,flag,flag,integral_indicator hu,integral_indicator hv,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
