module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Topology.Instances.Matrix

namespace OAI

/-!
# A linear map deforms to a diagonal matrix

For the comparison of coordinate Thom classes.
-/

namespace Yamabe.Cohomology.AlexanderSpanier.ThomCocycle

open Matrix

variable {ι : Type*} [Fintype ι]

private lemma diagonal_homotopy [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ∃ (D : ι → ℝ) (h : unitInterval → Matrix ι ι ℝ), Continuous h ∧
      h 0 = diagonal D ∧ h 1 = M ∧ ∀ t, (h t).det = M.det := by
  induction M using Matrix.diagonal_transvection_induction with
  | hdiag D _ =>
    exact ⟨D, fun _ ↦ diagonal D, continuous_const, rfl, rfl, fun _ ↦ rfl⟩
  | htransvec t =>
    rcases t with ⟨i, j, hij, c⟩
    change ∃ _ _, _ ∧ _ ∧ _ = transvection i j c ∧ ∀ _, _ = det (transvection i j c)
    refine ⟨fun _ ↦ 1, fun t ↦ transvection i j (t * c), ?_, ?_, ?_, ?_⟩
    · unfold transvection
      refine continuous_const.add (continuous_matrix fun x y ↦ ?_)
      simp only [single_apply]
      exact (continuous_subtype_val.mul continuous_const).if_const _ continuous_const
    · simp
    · simp
    · intro t
      simp only [det_transvection_of_ne i j hij]
  | hmul A B ha hb =>
    obtain ⟨D, h, hc, h0, h1, hd⟩ := ha
    obtain ⟨E, k, kc, k0, k1, kd⟩ := hb
    refine ⟨fun i ↦ D i * E i, fun t ↦ h t * k t, hc.mul kc, ?_, ?_, fun t ↦ ?_⟩
    · simp only [h0, k0, diagonal_mul_diagonal]
    · simp only [h1, k1]
    · rw [det_mul, det_mul, hd, kd]

/-- A diagonal homotopy preserving the determinant. Consequence:
the cochain rotation rule reduces to testing coordinate reflections. -/
public lemma diagonal_homotopy_apply (L : (ι → ℝ) ≃ₗ[ℝ] ι → ℝ) :
    ∃ (D : ι → ℝ) (g : C(unitInterval × (ι → ℝ), ι → ℝ)),
      (∏ i, D i) = L.toLinearMap.det ∧
      (∀ x, g (0, x) = D * x) ∧
      (∀ x, g (1, x) = L x) ∧
      (∀ t x, g (t, x) = 0 ↔ x = 0) := by
  classical
  obtain ⟨D, h, hc, h0, h1, hd⟩ := diagonal_homotopy (LinearMap.toMatrix' L.toLinearMap)
  simp only [LinearMap.det_toMatrix'] at hd
  refine ⟨D, ⟨fun p ↦ h p.1 *ᵥ p.2, (hc.comp continuous_fst).matrix_mulVec continuous_snd⟩,
    ?_, fun x ↦ ?_, fun x ↦ ?_, fun t x ↦ ?_⟩
  · exact (by simpa only [h0, det_diagonal] using hd 0)
  · change h 0 *ᵥ x = _
    rw [h0]
    exact funext (mulVec_diagonal D x)
  · change h 1 *ᵥ x = _
    rw [h1, LinearMap.toMatrix'_mulVec]
    rfl
  · have hu : IsUnit (h t) := by
      rw [isUnit_iff_isUnit_det, hd]
      simpa using L.det.isUnit
    change h t *ᵥ x = 0 ↔ _
    simpa only [mulVec_zero] using (mulVec_injective_of_isUnit hu).eq_iff (a := x) (b := 0)

end Yamabe.Cohomology.AlexanderSpanier.ThomCocycle

end OAI
