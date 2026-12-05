module

public import OAI.Yamabe.RoundSphere.ConformalFactor
public import OAI.Yamabe.Round.Metric
import Mathlib.Tactic.Module

namespace OAI

/-! A rescaled inverse chart on Mathlib's sphere. -/

public section

open Yamabe Yamabe.Round
open scoped ContDiff InnerProductSpace

namespace Yamabe.RoundSphere.InverseChart

noncomputable section

local instance : Fact (Module.finrank ℝ Ambient = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def fromCoordinates (p : Sphere4) (x : Coord4) : Sphere4 :=
  (chartAt Coord4 p).symm ((2 : ℝ) • x)

def coordinates (p x : Sphere4) : Coord4 :=
  ((2 : ℝ)⁻¹) • chartAt Coord4 p x

theorem chart_source (p : Sphere4) : (chartAt Coord4 p).source = {-p}ᶜ :=
  stereographic'_source (-p)

theorem chart_target (p : Sphere4) : (chartAt Coord4 p).target = Set.univ :=
  stereographic'_target (-p)

theorem fromCoordinates_ne (p : Sphere4) (x : Coord4) : fromCoordinates p x ≠ -p := by
  change fromCoordinates p x ∈ ({-p}ᶜ : Set Sphere4)
  rw [← chart_source]
  exact (chartAt Coord4 p).map_target (by rw [chart_target]; trivial)

theorem fromCoordinates_coordinates (p : Sphere4) {x : Sphere4} (hx : x ≠ -p) :
    fromCoordinates p (coordinates p x) = x := by
  rw [fromCoordinates, coordinates, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (chartAt Coord4 p).left_inv (by rw [chart_source]; exact hx)

theorem coordinates_fromCoordinates (p : Sphere4) (x : Coord4) : coordinates p
    (fromCoordinates p x) = x := by
  rw [coordinates, fromCoordinates, (chartAt Coord4 p).right_inv (by rw [chart_target]; trivial)]
  exact inv_smul_smul₀ (by norm_num) _

theorem fromCoordinates_zero (p : Sphere4) : fromCoordinates p 0 = p := by
  rw [fromCoordinates, smul_zero, ← chart_center p]
  exact (chartAt Coord4 p).left_inv (mem_chart_source Coord4 p)

theorem chart_smooth (p : Sphere4) : ContDiff ℝ ∞ (invChart p) := by
  rw [invChart_eq]
  have : ContDiff ℝ ∞ radial :=
    ((contDiff_norm_sq ℝ).add contDiff_const).inv (fun x => by positivity)
  have he : ContDiff ℝ ∞ (equator p) := (equator p).toContinuousLinearMap.contDiff
  exact this.fun_smul ((contDiff_const.fun_smul he).add
    (((contDiff_norm_sq ℝ).sub contDiff_const).fun_smul contDiff_const))

theorem fromCoordinates_smooth (p : Sphere4) :
    ContDiff ℝ ∞ (fun x => (fromCoordinates p x : Ambient)) :=
  (chart_smooth p).comp (contDiff_const.fun_smul contDiff_id)

theorem fromCoordinates_iso (p : Sphere4) (x v w : Coord4) :
    let d := fderiv ℝ (fun y => (fromCoordinates p y : Ambient)) x
    ⟪d v, d w⟫_ℝ = conformalFactor x ^ 2 * ⟪v, w⟫_ℝ := by
  have h := (((chart_smooth p).differentiable (by simp) ((2 : ℝ) • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (2 : ℝ)))
  dsimp only
  change ⟪fderiv ℝ (invChart p ∘ _) x v, fderiv ℝ (invChart p ∘ _) x w⟫_ℝ = _
  rw [h.fderiv]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, invChart_conformal]
  simp [real_inner_smul_left, real_inner_smul_right, radial, conformalFactor, norm_smul]
  field_simp
  ring

theorem fromCoordinates_inv (p : Sphere4) {x : Coord4} (hx : x ≠ 0) :
    fromCoordinates p (-(‖x‖ ^ 2)⁻¹ • x) = -fromCoordinates p x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  apply Subtype.ext
  change invChart p ((2 : ℝ) • _) = -invChart p ((2 : ℝ) • _)
  rw [invChart_eq p]
  simp [radial, norm_smul]
  match_scalars <;> field_simp <;> ring

open Filter Topology

theorem chart_smooth_extension (p : Sphere4) :
    ∃ f : Ambient → Coord4, (∀ x : Sphere4, f x = chartAt Coord4 p x) ∧
      ∀ x : Sphere4, x ≠ -p → ∃ t ∈ 𝓝 (x : Ambient), ContDiffOn ℝ ∞ f t := by
  let v : Ambient := ↑(-p)
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4
    (ne_zero_of_mem_unit_sphere (-p))).repr
  refine ⟨e ∘ stereoToFun v, fun _ => rfl, ?_⟩
  intro x hx
  refine ⟨_, ?_, e.toContinuousLinearEquiv.contDiff.comp_contDiffOn contDiffOn_stereoToFun⟩
  apply (isOpen_ne_fun (innerSL ℝ v).continuous continuous_const).mem_nhds
  change ⟪(↑(-p) : Ambient), (x : Ambient)⟫_ℝ ≠ 1
  rwa [real_inner_comm, Ne, ← sphere_ext_iff]

theorem coordinates_smooth_extension (p : Sphere4) :
    ∃ f : Ambient → Coord4, (∀ x : Sphere4, f x = coordinates p x) ∧
      ∀ x : Sphere4, x ≠ -p → ∃ t ∈ 𝓝 (x : Ambient), ContDiffOn ℝ ∞ f t := by
  obtain ⟨f, h₁, h₂⟩ := chart_smooth_extension p
  exact ⟨fun x => ((2 : ℝ)⁻¹) • f x, fun x => congrArg _ (h₁ x),
    fun x hx => (h₂ x hx).imp fun _ => And.imp_right fun h => contDiffOn_const.fun_smul h⟩

end

end Yamabe.RoundSphere.InverseChart

end

end OAI
