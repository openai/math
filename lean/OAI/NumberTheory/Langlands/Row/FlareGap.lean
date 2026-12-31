module

public import OAI.NumberTheory.Langlands.Row.Flaring
public import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.LMS.Basic

/-! The asymptotic gap and its invariance under padding. -/

public section

namespace OAI.NumberTheory.Langlands.Row

open CategoryTheory.Langlands
open Filter Topology
universe u
variable [GenericKit.{u}] [VelocityKit.{u}] [LMS.CompletionTheory.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable (A : Row (FB C))


variable (x y : A.Burst)

lemma flare_gap :
    Tendsto (fun t => gap (A.flare x t) (A.flare y t) / t)
      atTop (𝓝 (gap x y / A.dim)) := by
  have fx := Flaring.refl (A := A) x
  have fy := Flaring.refl (A := A) y
  rw [gap_eq x y, Score2.rk_eq, Score2.rk_eq]
  refine ((((fx.sup fy).val).sub fy.val).div_const A.dim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [gap_eq]
  have := A.dim_pos
  field_simp

lemma flare_pad (Q : Row (FB C)) :
    gap (FG.tensorFlag x (0 : Q.Burst)) (FG.tensorFlag y (0 : Q.Burst)) / (A * Q).dim =
      gap x y / A.dim := by
  apply tendsto_nhds_unique ((A * Q).flare_gap ..)
  refine (A.flare_gap x y).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [flare_mul _ _ ht, flare_mul _ _ ht, (FB.system C).gap_mul_left]


lemma normalized_gap_le :
    gap x y / A.dim ≤ dist x y / √(A.dim) := by
  refine le_of_tendsto_of_tendsto (A.flare_gap x y) (A.recession_flare x y) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  apply div_le_div_of_nonneg_right _ ht.le
  simpa [(FB.system C).mass] using BTMetric.gap_le_dist (A.flare x t) (A.flare y t)

end OAI.NumberTheory.Langlands.Row
