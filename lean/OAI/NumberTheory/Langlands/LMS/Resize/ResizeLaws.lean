module

public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.NumberTheory.Langlands.GaussianDefs
import OAI.Probability.Langlands.Call

/-! # Gaussian law and centering on resizing -/

public section

namespace OAI.NumberTheory.Langlands.LMS.Resize

open Geometry.Langlands Probability.Langlands

open ProbabilityTheory
variable {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS C} {c : ℝ}
    (f : Resize (0 : S.Section) c T)
    {A : Row C} {x y : S A}

lemma centered (h : S.Centered x) : T.Centered (f x) := by
  rw [Centered, ← f.map_mul, f.dist_zero, f.dist_zero, mul_pow, mul_pow]
  unfold Centered at h
  erw [h]; ring!

lemma gaussian (h : displacement x y = gaussianReal 0 (dist x y ^ 2).toNNReal) :
    displacement (f x) (f y) = gaussianReal 0 (dist (f x) (f y) ^ 2).toNNReal := by
  refine measure_ext_of_callPayoff (integrable_displacement ..)
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl) ?_
  intro t
  have eq : (displacement x y).map (fun s => c * s) =
      gaussianReal 0 (dist (f x) (f y) ^ 2).toNNReal := by
    rw [h, gaussianReal_map_const_mul,mul_zero,f.dist_eq]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg _)]
    ring
  obtain ⟨u,rfl⟩ : ∃ u, t = c * u := ⟨_, (mul_div_cancel₀ _ f.pos.ne').symm⟩
  rw [← eq,callPayoff_map_mul _ f.pos.le,callPayoff_displacement,callPayoff_displacement,
    ← f.map_shift, gap,gap, ← f.map_inf, f.rk_eq, f.rk_eq]
  ring

end OAI.NumberTheory.Langlands.LMS.Resize
