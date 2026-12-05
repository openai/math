module

public import OAI.Yamabe.TorusCap.LowModes.Flag
public import OAI.Yamabe.Manifolds.Lie.Adjoint
public import OAI.Yamabe.Monopole.GaugeGroupLie
public import OAI.Yamabe.Monopole.SpinorGauge
public import OAI.Yamabe.Monopole.TorusCentralizers
import OAI.Yamabe.Monopole.TorusLie
import OAI.Yamabe.Monopole.TorusMatter
import OAI.Yamabe.Manifolds.SmoothGroupHom.Representation

namespace OAI

set_option autoImplicit false

namespace Yamabe.TorusCap.LowModeAnalysis
open Yamabe.Monopole Yamabe.Manifolds LowModes

private theorem fixed_support {E I : Type*} (q : I → E → ℂ)
    (hext : ∀ x y, (∀ i, q i x = q i y) → x = y) (x y : E) (χ : I → Circle)
    (hy : ∀ i, q i y = (χ i : ℂ) * q i x) :
    (∀ i, χ i ≠ 1 → q i x = 0) ↔ y = x := by
  constructor
  · intro h
    apply hext; intro i
    rw [hy]
    by_cases hi : χ i = 1
    · rw [hi, Circle.coe_one, one_mul]
    · rw [h i hi, mul_zero]
  · rintro rfl i hi
    by_contra h
    apply hi
    apply Subtype.ext
    exact mul_right_cancel₀ h ((hy i).symm.trans (one_mul _).symm)

private theorem gauge_exists :
    ∃ ρ : GaugeGroup →G (ComplexAdjoint ≃L[ℝ] ComplexAdjoint), ∀ (g : GaugeGroup) (x y : GaugeAlgebra),
      ρ g (ComplexAdjoint.mk x y) = ComplexAdjoint.mk (Lie.Ad GaugeGroup g x) (Lie.Ad GaugeGroup g y) := by
  -- Transport the product action along mkL.
  refine ⟨((Lie.Ad GaugeGroup).prodGL (Lie.Ad GaugeGroup)).conjGL ComplexAdjoint.mkL, ?_⟩
  intro g x y
  rw [SmoothGroupHom.conjGL_apply_apply, SmoothGroupHom.prodGL_apply_apply, ComplexAdjoint.mkL_symm_apply,
    ComplexAdjoint.re_mk, ComplexAdjoint.im_mk, ComplexAdjoint.mkL_apply]

public theorem exists_gauge :
    ∃ ρ : GaugeGroup →G (ComplexAdjoint ≃L[ℝ] ComplexAdjoint),
      (∀ (g : GaugeGroup) (x y : GaugeAlgebra), ρ g (ComplexAdjoint.mk x y) = ComplexAdjoint.mk (Lie.Ad GaugeGroup g x) (Lie.Ad GaugeGroup g y)) ∧
      (∀ (a : Axis) (d : DiagonalTorus) (z : ComplexAdjoint),
        ComplexAdjoint.root a (ρ (DiagonalTorus.gauge d) z) = (a.char d : ℂ) * ComplexAdjoint.root a z) ∧
      (∀ (t : TorusAngles) (z : ComplexAdjoint), z ∈ LowModes.transverseSpace t ↔ ρ (DiagonalTorus.gauge t.diag) z = z) := by
  obtain ⟨ρ,hρ⟩ := gauge_exists
  have hroot (a : Axis) (d : DiagonalTorus) (z : ComplexAdjoint) :
      ComplexAdjoint.root a (ρ (DiagonalTorus.gauge d) z) = (a.char d : ℂ) * ComplexAdjoint.root a z := by
    rw [← ComplexAdjoint.mk_eta z, hρ, ComplexAdjoint.root_mk, ComplexAdjoint.root_mk,
      GaugeAlgebra.root_ad_gauge, GaugeAlgebra.root_ad_gauge]
    ring
  refine ⟨ρ, hρ, hroot, fun t z => ?_⟩
  simp only [mem_transverseSpace, mem_axes]
  exact fixed_support (fun a => ComplexAdjoint.root a) (fun _ _ => ComplexAdjoint.ext) _ _
    (fun a => a.char t.diag) (fun a => hroot a _ _)

public theorem mem_axialSpace_iff {t : TorusAngles} {x : GaugeAlgebra} :
    x ∈ axialSpace t ↔ Lie.Ad GaugeGroup (DiagonalTorus.gauge t.diag) x = x :=
  (t.fixed_iff x).symm

public theorem mem_spinorSpace_iff {t : TorusAngles} {w : Spinor} :
    w ∈ spinorSpace t ↔ Spinor.gauge (DiagonalTorus.gauge t.diag) w = w := by
  rw [mem_spinorSpace, Spinor.fixed_gauge_diag]

end Yamabe.TorusCap.LowModeAnalysis

end OAI

namespace OAI

set_option autoImplicit false

namespace Yamabe.TorusCap
open Yamabe.Monopole Yamabe.Manifolds

public theorem ComplexAdjoint.exists_gauge :
    ∃ ρ : GaugeGroup →G (ComplexAdjoint ≃L[ℝ] ComplexAdjoint),
      (∀ (g : GaugeGroup) (x y : GaugeAlgebra), ρ g (ComplexAdjoint.mk x y) = ComplexAdjoint.mk (Lie.Ad GaugeGroup g x) (Lie.Ad GaugeGroup g y)) ∧
      (∀ (a : Axis) (d : DiagonalTorus) (z : ComplexAdjoint),
        ComplexAdjoint.root a (ρ (DiagonalTorus.gauge d) z) = (a.char d : ℂ) * ComplexAdjoint.root a z) ∧
      (∀ (t : TorusAngles) (z : ComplexAdjoint), z ∈ LowModes.transverseSpace t ↔ ρ (DiagonalTorus.gauge t.diag) z = z) :=
  LowModeAnalysis.exists_gauge

public theorem LowModes.mem_axialSpace_iff {t : TorusAngles} {x : GaugeAlgebra} :
    x ∈ LowModes.axialSpace t ↔ Lie.Ad GaugeGroup (DiagonalTorus.gauge t.diag) x = x :=
  LowModeAnalysis.mem_axialSpace_iff

public theorem LowModes.mem_spinorSpace_iff {t : TorusAngles} {w : Spinor} :
    w ∈ LowModes.spinorSpace t ↔ Spinor.gauge (DiagonalTorus.gauge t.diag) w = w :=
  LowModeAnalysis.mem_spinorSpace_iff

end Yamabe.TorusCap

end OAI

namespace OAI

/-! Gauge action on transverse values; soft spaces as fixed-point spaces. -/

set_option autoImplicit false

public noncomputable section

namespace Yamabe.TorusCap
open Yamabe.Monopole Yamabe.Manifolds

namespace ComplexAdjoint

/-- Complexified adjoint representation. -/
def gauge : GaugeGroup →G (ComplexAdjoint ≃L[ℝ] ComplexAdjoint) := exists_gauge.choose

theorem gauge_mk (g : GaugeGroup) (x y : GaugeAlgebra) :
    gauge g (mk x y) = mk (Lie.Ad GaugeGroup g x) (Lie.Ad GaugeGroup g y) :=
  exists_gauge.choose_spec.1 g x y

@[simp] theorem re_gauge (g : GaugeGroup) (z : ComplexAdjoint) :
    re (gauge g z) = Lie.Ad GaugeGroup g (re z) := by
  rw [← mk_eta z, gauge_mk, re_mk, re_mk]

@[simp] theorem im_gauge (g : GaugeGroup) (z : ComplexAdjoint) :
    im (gauge g z) = Lie.Ad GaugeGroup g (im z) := by
  rw [← mk_eta z, gauge_mk, im_mk, im_mk]

theorem root_gauge_gauge (a : Axis) (d : DiagonalTorus) (z : ComplexAdjoint) :
    root a (gauge (DiagonalTorus.gauge d) z) = (a.char d : ℂ) * root a z :=
  exists_gauge.choose_spec.2.1 a d z

end ComplexAdjoint

namespace LowModes

theorem mem_transverseSpace_iff {t : TorusAngles} {z : ComplexAdjoint} :
    z ∈ transverseSpace t ↔ ComplexAdjoint.gauge (DiagonalTorus.gauge t.diag) z = z :=
  ComplexAdjoint.exists_gauge.choose_spec.2.2 t z

theorem mem_transverseSpace_iff_re_im {t : TorusAngles} {z : ComplexAdjoint} :
    z ∈ transverseSpace t ↔ ComplexAdjoint.re z ∈ axialSpace t ∧ ComplexAdjoint.im z ∈ axialSpace t := by
  rw [mem_transverseSpace_iff, mem_axialSpace_iff, mem_axialSpace_iff, ← ComplexAdjoint.re_gauge, ← ComplexAdjoint.im_gauge]
  exact ⟨fun h => ⟨congrArg ComplexAdjoint.re h, congrArg ComplexAdjoint.im h⟩, fun h => ComplexAdjoint.ext_re_im h.1 h.2⟩

end LowModes
end Yamabe.TorusCap

end

end OAI
