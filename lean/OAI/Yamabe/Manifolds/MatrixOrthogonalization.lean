module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

namespace OAI

/-!
# Orthogonalization of a representation by averaging
-/

namespace Yamabe.Manifolds
open Module

private theorem invariant_aux {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : InnerProductSpace.Core ℝ E)
    (h : finrank ℝ E = finrank ℝ F) :
    ∃ e : E ≃ₗ[ℝ] F, ∀ x y, inner ℝ (e x) (e y) = c.inner x y := by
  let := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore c.toCore
  let e := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr h)
  exact ⟨e.toLinearEquiv, e.inner_map_map⟩

variable {G E F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

open MeasureTheory

/-- Coordinates in which a continuous representation of a compact group is orthogonal. -/
public theorem invariant_equiv (ρ : G →* (E →L[ℝ] E)) (hρ : Continuous ρ)
    (h : finrank ℝ E = finrank ℝ F) :
    ∃ e : E ≃L[ℝ] F, ∀ g x, ‖e (ρ g x)‖ = ‖e x‖ := by
  borelize G
  let f := (LinearEquiv.ofFinrankEq E F h).toContinuousLinearEquiv
  let μ : Measure G := Measure.haar
  let B (x y : E) (g : G) := inner ℝ (f (ρ g⁻¹ x)) (f (ρ g⁻¹ y))
  have bc (x y) : Continuous (B x y) := by unfold B; fun_prop
  have bi (x y) : Integrable (B x y) μ := by
    obtain ⟨m, hm⟩ := (isCompact_range (bc x y).norm).bddAbove
    exact .of_bound (bc x y).aestronglyMeasurable m (.of_forall fun g => hm ⟨g, rfl⟩)
  have bn (x) : 0 ≤ B x x := fun _ => real_inner_self_nonneg
  let c : InnerProductSpace.Core ℝ E := {
    inner x y := ∫ g, B x y g ∂μ
    conj_inner_symm x y := by simp [B, real_inner_comm]
    re_inner_nonneg x := integral_nonneg (bn x)
    add_left x y z := by rw [← integral_add (bi x z) (bi y z)]; simp [B, inner_add_left]
    smul_left x y r := by rw [← integral_const_mul]; simp [B, real_inner_smul_left]
    definite x hx := by
      by_contra hn
      have hp : B x x 1 ≠ 0 := by simpa [B] using hn
      exact (integral_pos_of_integrable_nonneg_nonzero (bc x x) (bi x x) (bn x) hp).ne' hx
  }
  obtain ⟨e, he⟩ := invariant_aux c h
  refine ⟨e.toContinuousLinearEquiv, fun g x => ?_⟩
  change ‖e _‖ = ‖e x‖
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, he, he]
  congr 1
  change (∫ t, B (ρ g x) (ρ g x) t ∂μ) = ∫ t, B x x t ∂μ
  simpa [B] using (integral_mul_left_eq_self (μ := μ) (B x x) g⁻¹)

end Yamabe.Manifolds

end OAI
