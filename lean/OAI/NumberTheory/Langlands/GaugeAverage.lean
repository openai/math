module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Calibration
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeMap
import OAI.NumberTheory.Langlands.AFExact
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Calibrating averages

The mean slopes at zero are identical for two evaluated realizations
with common calibration. Helper for P2 fc:O12:law.
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith MeasureTheory Filter
open scoped Ac Topology

namespace ArithmeticIntersections.Arith

variable {R : Arith}

/-- Tensoring any object with a size-zero torsion keeps size zero. -/
theorem IsTorsionSize.tensor_eq_zero {l : R.C → ℝ} (hl : IsTorsionSize l)
    {Y} [IsTorsion Y] (hY : l Y = 0) (X) : l (X ⊗ₒ Y) = 0 := by
  refine le_antisymm ?_ (hl.nonneg _)
  obtain ⟨A, f, hA, hf⟩ := R.cover' X
  have : IsBundle A := ⟨hA⟩
  calc
    _ ≤ l (A ⊗ₒ Y) := hl.le_of_epic ((R.rightExact_right Y).map_epic hf)
    _ = 0 := by rw [hl.tensor_left, hY, mul_zero]

namespace Place

variable [SlopeKit R] (v : R.Place) (X : R.C)

omit [SlopeKit R] in
private theorem itrace (t) : Integrable (fun e => e.trace X t) v.law :=
  (Eval.continuous_trace v X t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)


private theorem islope (t) : Integrable (fun e => e.slope X t) v.law := by
  obtain ⟨A, f, hA, hf⟩ := R.cover' X
  have : IsBundle A := ⟨hA⟩
  refine (integrable_const (R.rk A)).mono'
    (Eval.lowerSemicontinuous_slope v X t).measurable.aestronglyMeasurable (.of_forall fun e => ?_)
  change ‖e.slope X t‖ ≤ _
  rw [Real.norm_of_nonneg (e.slope_nonneg ..)]
  exact (e.slope_le_of_epic hf t).trans_eq (e.slope_bundle (Bundle.of A) t)

private theorem tendsto_itrace :
    Tendsto (fun s => (∫ e, e.trace X s ∂v.law) / s) (𝓝[>] 0)
      (𝓝 (∫ e, e.slope X 0 ∂v.law)) := by
  simp_rw [← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence (fun e => e.slope X 0)
    (.of_forall fun s => ((v.itrace X s).div_const s).aestronglyMeasurable) ?_
    (v.islope X 0) (.of_forall fun e => e.tendsto_trace_div _)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  refine .of_forall fun e => ?_
  rw [Real.norm_of_nonneg (div_nonneg (e.trace_nonneg ..) hs.le), div_le_iff₀ hs]
  exact (e.trace_bounds X hs.le).2

end Place
end ArithmeticIntersections.Arith

namespace FundamentalCurve.Gauge

variable {R S : Arith} [SlopeTensor S] [TotalOnKit S]
  {g : Gauge R} {i : TMap R S} {v : S.Place} {s t : ℝ}
  (h : g.Tight i v s t) (hr : ∀ A, S.rank (i.g A) = R.rank A)

include h hr

private theorem deg_tensor (X : R.C) :
    S.deg (i.c (X ⊗ₒ g.U.quot)) =
      v.weight * ∫ e, e.trace (i.c (X ⊗ₒ g.U.quot)) t ∂v.law := by
  have : IsTorsion (i.c (X ⊗ₒ g.U.quot)) :=
    S.rk_eq_zero.mp ((S.rank_iso (i.fiber.app _)).trans
      ((hr _).trans (IsTorsion.rk_eq _)))
  have hl := v.isBoundedSize_total.compl.toIsTorsionSize.compTMap i hr
  have hdeg : S.deg (i.c (X ⊗ₒ g.U.quot)) = v.total (i.c (X ⊗ₒ g.U.quot)) :=
    sub_eq_zero.mp (hl.tensor_eq_zero (sub_eq_zero.mpr h.spends.symm) X)
  rw [hdeg, ← v.totalOn_univ, Place.totalOn, setIntegral_univ]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun e => by
    dsimp
    rw [((h.between e).done_tensor X).loss, ENNReal.toReal_ofReal (e.trace_nonneg ..)]

theorem Tight.deg_lower (X : R.C) (hs : 0 ≤ s) (hst : s ≤ t) :
    v.weight * (g.B.rank * ∫ e, e.trace (i.c X) s ∂v.law)
     ≤ S.deg (i.c (X ⊗ₒ g.U.quot)) := by
  rw [deg_tensor h hr, ← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ v.weight_pos.le
  refine integral_mono ((v.itrace ..).const_mul _) (v.itrace ..) fun e => ?_
  rw [← eval_trace_tensor_bundle hr, ← (h.between e).trace_tensor_eq hr _ hs]
  exact e.trace_mono _ hst

theorem Tight.deg_upper (X : R.C) (ht : 0 ≤ t) :
    S.deg (i.c (X ⊗ₒ g.U.quot))
     ≤ v.weight * (g.B.rank * (t * ∫ e, e.slope (i.c X) 0 ∂v.law)) := by
  rw [deg_tensor h hr, ← integral_const_mul t, ← integral_const_mul g.B.rank]
  apply mul_le_mul_of_nonneg_left _ v.weight_pos.le
  refine integral_mono (v.itrace ..) (((v.islope ..).const_mul _).const_mul _) fun e => ?_
  dsimp
  calc
    _ ≤ e.trace (i.c (X ⊗ₒ g.B.obj)) t := e.trace_le_of_epic (i.exactC.map_epic
      ((R.rightExact_left X).map_epic g.U.short.epic)) _
    _ ≤ _ := by
      rw [eval_trace_tensor_bundle hr, mul_comm t]
      exact mul_le_mul_of_nonneg_left (e.trace_bounds _ ht).2 g.pos.le

end FundamentalCurve.Gauge

namespace FundamentalCurve.CommonCalibration

variable {R S : Arith} {i j : TMap R S} {v : S.Place} {c : ℝ}

theorem symm (h : CommonCalibration i j v c) : CommonCalibration j i v c⁻¹ where
  pos := inv_pos.mpr h.pos
  rank := h.rank'
  rank' := h.rank
  deg X := by rw [h.deg, inv_mul_cancel_left₀ h.pos.ne']
  tight _ _ hs hst := by
    obtain ⟨g, hi, hj⟩ := h.tight (mul_pos (inv_pos.mpr h.pos) hs)
      (mul_lt_mul_of_pos_left hst (inv_pos.mpr h.pos))
    rw [mul_inv_cancel_left₀ h.pos.ne', mul_inv_cancel_left₀ h.pos.ne'] at hj
    exact ⟨g,hj,hi⟩

variable [SlopeTensor S] [TotalOnKit S] (h : CommonCalibration i j v c)
include h

private theorem slope_le (X : R.C) :
    (∫ e, e.slope (i.c X) 0 ∂v.law) ≤ (∫ e, e.slope (j.c X) 0 ∂v.law) := by
  refine le_of_tendsto (v.tendsto_itrace _) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [div_le_iff₀' hs]
  refine ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
    Tendsto id (𝓝[>] s) (𝓝 s)).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with t (hst : s < t)
  obtain ⟨g, hi, hj⟩ := h.tight hs hst
  have a := mul_le_mul_of_nonneg_left (hi.deg_lower h.rank X hs.le hst.le) h.pos.le
  rw [← h.deg] at a
  have b := a.trans (hj.deg_upper h.rank' X (mul_pos h.pos (hs.trans hst)).le)
  rwa [mul_left_comm c v.weight, mul_left_comm c g.B.rank, mul_assoc c t,
    mul_le_mul_iff_of_pos_left v.weight_pos, mul_le_mul_iff_of_pos_left g.pos,
    mul_le_mul_iff_of_pos_left h.pos] at b

theorem integral_slope (X : R.C) :
    (∫ e, e.slope (i.c X) 0 ∂v.law) = (∫ e, e.slope (j.c X) 0 ∂v.law) :=
  (h.slope_le X).antisymm (h.symm.slope_le X)

end FundamentalCurve.CommonCalibration
end OAI.NumberTheory.Langlands
