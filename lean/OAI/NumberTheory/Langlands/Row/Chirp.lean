module

public import OAI.NumberTheory.Langlands.Row.Flaring
public import OAI.NumberTheory.Langlands.VelocityChip
import OAI.NumberTheory.Langlands.VelocityLaws
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.BL.BLInterval

/-! A through-column flares by reading windows. -/

public section
namespace OAI.NumberTheory.Langlands.Row

open CategoryTheory.Langlands

open FB
universe u
variable [GenericKit.{u}] [VelocityKit.{u}] [LMS.CompletionTheory.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable (A : Row (FB C))

lemma chirp (s : A.Burst) (k : Sb (gen C A.obj)) {lo hi : ℝ} (hl : lo < hi)
    (hs : ∀ u, s.ge u = if u ≤ lo then ⊤ else if u ≤ hi then k else ⊥)
    {t : ℝ} (ht : 0 ≤ t) :
    A.flare s t = shift (A.point (BL.ofSb (genRed (t * (hi-lo)) k))) (t*hi) := by
  have hp : 0 < hi - lo := sub_pos.mpr hl
  have e : s = ((Score2.ind k).scale (hi-lo)).addConst lo := by
    ext u : 2
    simp [hs, Score.ge_scale _ hp, div_le_iff₀ hp]
  apply A.asCell.injective
  rw [asCell_flare, e, LForm.velocity_addConst_ray _ _ _ ht,
    LForm.velocity_scale_ray _ _ hp.le ht, LForm.ray_ind_base _ (mul_nonneg ht hp.le)]
  rw [← A.asCell_point, show BL.move = fun x : BL A.obj => shift x from rfl,
    A.point_shift, asCell_shift, asCell_shift, shift_shift]
  congr 1
  ring


omit [GenericKit] [VelocityKit] [LengthComplete C] in
lemma chirp_gap {d : ℝ} (hd : 0 ≤ d) (x y : Sb (win d A.obj)) (r : ℝ) :
    gap (shift (A.point (BL.ofSb x)) r) (shift (A.point (BL.ofSb y)) r) ≤
      A.dim⁻¹ * dist x y := by
  rw [gap_shift_shift, A.gap_point, BL.gap_ofSb hd, dist_eq_rdist]
  exact mul_le_mul_of_nonneg_left (gap_le_rdist ..) (inv_nonneg.mpr A.dim_pos.le)

end OAI.NumberTheory.Langlands.Row
