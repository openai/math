module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Pigment
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PairCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity
import OAI.Combinatorics.Langlands.GapInf
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkCapacity
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Mask capacity bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open Combinatorics.Langlands

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [LevelSourceAPI] (A : T.Atlas) [A.Valid] {w : ℝ}

variable [A.Unit] (hw : 0 ≤ w)

attribute [local instance] sideFin

theorem mask_rank (f : Paint T y) : max (w-cost f) 0 ≤ rk (mask A hw f) := by
  have top : rk (⊤ : (T.prod J).pred (A.wire hw)) = w := by
    rw [← A.kernel_zero y hw, A.rk_kernel, A.mult]
    simp [hw]
  refine max_le ?_ ((T.prod J).rk_nonneg _)
  have h : gap ⊤ (mask A hw f) ≤ cost f := by
    refine (gap_finset_inf_right _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [gap, top_inf_eq, top, A.rk_kernel, A.mult, one_mul]
    exact sub_le_comm.mp (le_max_left ..)
  rw [gap, top_inf_eq, top] at h
  exact sub_le_comm.mp h


theorem mask_capacity {e : T.Active y} [e.Valid]
    (d : e.Diagonal) (f : Paint T y) (X : B.R.N) :
    e.R.capacity w ((e.F.bundle X).dark (pigment d f)).obj ≤
      rk ((T.prod J).ten.cyl X (mask A hw f)) := by
  have hr : e.R.rk (e.F.bundle X).obj = (T.prod J).mass X := by
    rw [← Bundle.rank_eq_rk, ← WireSys.rk_top, ← e.rk_cut, e.cut_top, Sb.rk_top]
    rfl
  rw [Bundle.capacity_dark _ (pigment_le d f), (e.neutral_bundle X).obj.capacity,
    deg_pigment, ← sub_eq_add_neg, hr, (T.prod _).rk_cyl]
  exact mul_le_mul_of_nonneg_right (mask_rank A hw f) ((T.prod J).mass_nonneg X)

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
