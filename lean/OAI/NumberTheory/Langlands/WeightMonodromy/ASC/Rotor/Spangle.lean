module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Glow
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Stitch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarLayer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-! Stitch a halo via specialization. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith
variable {R : Arith} [LengthComplete R.G] [LMS.CompletionTheory.{0}]
    [LMS.JTheory.{0}]

theorem exists_glow (v : R.Place) [v.canSpec.Good] :
    ∃ l, Glow v.canSun l := glow_of_sequence _ v.canSun.laws.J_seq

variable {v : R.Place} [v.canSpec.Good] {l : Halo v}

private theorem continuous_J (A : Row R.B) (x : R.generic A) :
    Continuous (v.canSun.J x) := by
  apply LipschitzWith.continuous (K := ⟨dist x 0, dist_nonneg⟩)
  apply LipschitzWith.of_dist_le_mul
  intro z u
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨v.canSun.laws.J_lip_right x z u, by
    rw [dist_comm z]
    exact v.canSun.laws.J_lip_right x u z⟩

theorem Glow.stitches (g : Glow v.canSun l) (hv : v.weight = 1) : l.Stitches where
  continuous A u := by
    rw [funext (g A u)]
    exact continuous_const.mul (continuous_J ..)
  patch A u x := by
    rw [g, v.canSpec.d_solar_lat, hv, one_mul, Bundle.d_form]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
