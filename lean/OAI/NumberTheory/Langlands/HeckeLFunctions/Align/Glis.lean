module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Blot
public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeightBasic
public import OAI.NumberTheory.Langlands.Schatten.Columns
import OAI.NumberTheory.Langlands.QuatStr.Rank

/-!
# Glissando into Hilbert–Schmidt operators
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open Schatten InnerProductSpace
open scoped PTensor

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (Q : QuatStr E)

private def rake : E ⊗π[ℝ] E →L[ℝ] HS ℝ E E :=
  PTensor.lift (HS.rankOne ℝ).flip

private def turn (q : Q4) : E ⊗π[ℝ] E →L[ℝ] HS ℝ E E :=
  let R := (Q.act q).toLinearIsometry.toContinuousLinearMap
  rake ∘L PTensor.map R R

private lemma rake_le : ‖rake (E := E)‖ ≤ 1 := by
  rw [rake, PTensor.norm_lift, ContinuousLinearMap.opNorm_flip]
  exact HS.norm_rankOne_le _

private lemma turn_le (q : Q4) : ‖turn Q q‖ ≤ 1 := by
  apply (ContinuousLinearMap.opNorm_comp_le ..).trans
  rw [← one_mul 1]
  refine mul_le_mul rake_le ((PTensor.norm_map_le ..).trans ?_) (norm_nonneg _) zero_le_one
  rw [← one_mul 1]
  exact mul_self_le_mul_self (norm_nonneg _) (LinearIsometry.norm_toContinuousLinearMap_le _)

public section

/-- Quaternionic projection, valued in HS. -/
def glis : E ⊗π[ℝ] E →L[ℝ] HS ℝ E E :=
  (4:ℝ)⁻¹ • ∑ q, turn Q q

lemma glis_le : ‖glis Q‖ ≤ 1 := by
  rw [glis, norm_smul]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
    (Finset.sum_le_sum fun _ _ => turn_le Q _)) (norm_nonneg _)).trans
  norm_num [Q4.card]

lemma dist_glis_le (x y : E ⊗π[ℝ] E) : dist (glis Q x) (glis Q y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((glis Q).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (glis_le Q))

lemma glis_tmul (x y : E) :
    glis Q (x ⊗πₜ[ℝ] y) =
      (4:ℝ)⁻¹ • ∑ q, HS.rankOne ℝ (Q.act q y) (Q.act q x) := by
  rw [glis, smul_apply, sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
  rw [turn, ContinuousLinearMap.comp_apply, PTensor.map_tmul, rake, PTensor.lift_tmul]
  rfl

lemma val_glis (z : E ⊗π[ℝ] E) : (glis Q z).val = crossProj Q z := by
  suffices HS.valL ℝ E E ∘L glis Q = crossProj Q from DFunLike.congr_fun this z
  refine PTensor.ext fun x y => ?_
  rw [ContinuousLinearMap.comp_apply, glis_tmul, map_smul, map_sum, crossProj_tmul,
    Q.proj_rankOne_sum]
  simp only [HS.valL_apply, HS.val_rankOne]

lemma glis_commutes (z : E ⊗π[ℝ] E) : Q.Commutes (glis Q z).val := by
  rw [val_glis]; exact Q.commutes_proj _

lemma inner_glis_tmul {M : HS ℝ E E} (h : Q.Commutes M.val) (x y : E) :
    ⟪M, glis Q (x ⊗πₜ[ℝ] y)⟫_ℝ = ⟪M.val x, y⟫_ℝ := by
  rw [glis_tmul, real_inner_smul_right, inner_sum]
  unfold QuatStr.Commutes at h
  simp_rw [HS.inner_rankOne_right, h, LinearIsometryEquiv.inner_map_map]
  simp [Q4.card]

lemma inner_glis_tmul_pair (x y a b : E) :
    ⟪glis Q (2 • (x ⊗πₜ[ℝ] y)), glis Q (2 • (a ⊗πₜ[ℝ] b))⟫_ℝ =
      (⟪x,a⟫_ℂ * star ⟪y,b⟫_ℂ + Q.omega x a * star (Q.omega y b)).re := by
  rw [map_nsmul, map_nsmul, two_smul, inner_add_left, ← two_mul, two_smul, inner_add_right,
    ← two_mul, inner_glis_tmul _ (glis_commutes Q _), val_glis, crossProj_tmul,
    Q.proj_rankOne_complex, real_inner_smul_left, inner_add_left]
  change 2 * (2 * (4⁻¹ * ((⟪⟪x,a⟫_ℂ • y, b⟫_ℂ).re + (⟪⟪Q.J x,a⟫_ℂ • Q.J y,b⟫_ℂ).re))) = _
  have h (z w : ℂ) : ((starRingEnd ℂ) z * w).re = (z * star w).re := by simp
  simp_rw [inner_smul_left, Q.omega_apply, Complex.add_re, h]
  ring

variable {ι : Type} [Fintype ι]

lemma inner_glis_spread {M : HS ℝ E E} (h : Q.Commutes M.val) (u v : ι → E) :
    ⟪M, glis Q (spread u v)⟫_ℝ = 2 * ∑ i, ⟪M.val (u i), v i⟫_ℝ := by
  simp_rw [spread, map_sum, inner_sum, map_nsmul, two_smul, inner_add_right,
    inner_glis_tmul Q h]
  rw [Finset.sum_add_distrib, two_mul]

lemma norm_glis_spread_sq (u v : ι → E) :
    ‖glis Q (spread u v)‖^2 =
      ∑ i, ∑ j, (⟪u i, u j⟫_ℂ * star ⟪v i,v j⟫_ℂ +
        Q.omega (u i) (u j) * star (Q.omega (v i) (v j))).re := by
  simp_rw [← real_inner_self_eq_norm_sq, spread, map_sum, sum_inner, inner_sum,
    inner_glis_tmul_pair]

end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
