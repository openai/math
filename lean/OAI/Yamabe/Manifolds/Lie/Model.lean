module
public import OAI.Yamabe.Manifolds.Lie.Charts
public import OAI.Yamabe.Manifolds.Lie.Basic

namespace OAI

/-!
# Manifold structure of a Lie group

Regularity, and a coordinate formula for derivatives on Lie groups.
Open `scoped LieCharts` for instances.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Set Filter Topology
open scoped Yamabe.NormedInstances

universe u v

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

open scoped LieCharts

namespace Lie

theorem coord_def (x y : G) : coord x y = log G (x⁻¹ * y) := rfl

theorem inverseCoord_def (x : G) : inverseCoord x = fun z ↦ x * exp G z := rfl

theorem coord_self (x : G) : coord x x = 0 := by simp [coord_def]

theorem mem_chartSource {x y : G} :
    y ∈ chartSource x ↔ LieGroup.mark (x⁻¹ * y) = x⁻¹ * y :=
  eq_inv_mul_iff_mul_eq.symm

private theorem mem (x : G) : x ∈ chartSource x := by
  rw [mem_chartSource, inv_mul_cancel]
  exact LieGroup.valid_domain.one

private theorem isOpen (x : G) : IsOpen (chartSource x) := by
  have h : chartSource x = (fun y ↦ x⁻¹ * y) ⁻¹' {z | LieGroup.mark z = z} := Set.ext fun _ ↦ mem_chartSource
  rw [h]
  exact LieGroup.valid_domain.isOpen.preimage (continuous_const.mul continuous_id)

private theorem back_left {x y : G} (hy : y ∈ chartSource x) :
    x * exp G (coord x y) = y := by
  have h : exp G (coord x y) = x⁻¹ * y := LieGroup.valid_domain.exp_log (mem_chartSource.mp hy)
  rw [h, mul_inv_cancel_left]

private theorem isOpen_image (x z : G) : IsOpen (coord x '' (chartSource x ∩ leafSet z)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
  have h₁ : ∀ᶠ a in 𝓝 (coord x y), x * exp G a ∈ chartSource x :=
    (continuous_const.mul (continuous_exp G)).continuousAt.eventually
      ((isOpen x).eventually_mem (by simpa only [Pi.mul_apply, back_left hy]))
  have h₂ : ∀ᶠ a in 𝓝 (coord x y), log G (exp G a) = a :=
    LieGroup.valid_domain.log_exp_eventually (mem_chartSource.mp hy)
  filter_upwards [h₁, h₂] with a ha ea
  exact ⟨_, ⟨ha, Unparameterized.leaf _ _⟩, by rw [coord_def, inv_mul_cancel_left, ea]⟩

end Lie

namespace LieCharts

open Lie

scoped instance (priority := 10) {n : ℕ∞} : RegularModel G n where
  mem := Lie.mem
  isOpen := Lie.isOpen
  leftInv _ _ hy := back_left hy
  smoothOn_coord x y hy := by
    have h : SmoothAt ⊤ (log G) (x⁻¹ * y) := LieGroup.valid_domain.smoothAt_log (mem_chartSource.mp hy)
    exact (h.of_le le_top).comp_smoothWithin (smooth_const.gmul smooth_id).smoothWithin
  smoothOn_chartInverse x := (smooth_const.gmul (((smooth_exp G).of_le le_top).comp smooth_snd)).smoothOn
  uniqueDiff x y := (isOpen_image x y).uniqueDiffOn
  denseInterior x y := by rw [(isOpen_image x y).interior_eq]; exact subset_closure

scoped instance (priority := 10) : Boundaryless G where
  inside x := (isOpen_image x x).mem_nhds ⟨x, ⟨mem x, rfl⟩, rfl⟩

end LieCharts

namespace Lie

theorem diff_eq {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : G → Y) (x : G) :
    diff f x = fderiv ℝ (fun v ↦ coord (f x) (f (x * exp G v))) 0 := by
  have h : leafTargetOn x univ ∈ 𝓝 (coord x x) := by
    rw [leafTargetOn, inter_univ]
    exact Boundaryless.inside x
  rw [diff, diffWithin, fderivWithin_of_mem_nhds h, coord_self]
  rfl

theorem logDerivative_eq (f : G → H) (x : G) :
    logDerivative f x = fderiv ℝ (fun v ↦ log H ((f x)⁻¹ * f (x * exp G v))) 0 :=
  diff_eq f x

theorem logDerivative_eq_dLie (p : G →G H) (x : G) : logDerivative p x = p.dLie := by
  rw [logDerivative_eq]
  simp_rw [map_mul, inv_mul_cancel_left]
  rfl

theorem logDerivative_mul_left (a x : G) :
    logDerivative (fun y ↦ a * y) x = ContinuousLinearMap.id ℝ _ := by
  rw [logDerivative_eq]
  simp_rw [← mul_assoc a, inv_mul_cancel_left]
  have h : (fun v ↦ log G (exp G v)) =ᶠ[𝓝 0] id := log_exp_ee G
  rw [h.fderiv_eq, fderiv_id]

end Lie
end Yamabe.Manifolds

end

end

end OAI
