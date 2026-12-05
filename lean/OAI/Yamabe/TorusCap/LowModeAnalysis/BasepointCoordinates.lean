module

public import OAI.Yamabe.TorusCap.LowModes.Spaces
public import OAI.Yamabe.TorusCap.FullTrace.Identities
import OAI.Yamabe.TorusCap.LowModeAnalysis.Parallel
import OAI.Yamabe.TorusCap.LowModes.Action

namespace OAI

/-!
# Identification of soft modes via value at zero
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.TorusCap.LowModeAnalysis

open Yamabe.Monopole Yamabe.Manifolds
open LowModes TangentialTrace

variable (t : TorusAngles)

namespace Identify

def load (d : ModeCoordinates t) : TangentialFiber :=
  TangentialFiber.mk ![d.1, ComplexAdjoint.re d.2.1, ComplexAdjoint.im d.2.1] d.2.2

theorem fixed_load (d : ModeCoordinates t) : TangentialFiber.uniformAct
    (DiagonalTorus.gauge t.diag) (load t d) = load t d := by
  apply TangentialFiber.ext
  · intro i
    rw [TangentialFiber.a_uniformAct, load, TangentialFiber.a_mk, ← mem_axialSpace_iff]
    obtain ⟨h₁,h₂⟩ := mem_transverseSpace_iff_re_im.mp d.2.1.2
    fin_cases i
    · exact d.1.2
    · exact h₁
    · exact h₂
  · rw [TangentialFiber.v_uniformAct, load, TangentialFiber.v_mk, ← mem_spinorSpace_iff]
    exact d.2.2.2

def valAtZero : TangentialTrace →L[ℝ] TangentialFiber := eval 0 ∘L projection t .low

theorem valAtZero_apply (u : TangentialTrace) : valAtZero t u = projection t .low u 0 := by
  simp [valAtZero]

theorem fixed_valAtZero (u : TangentialTrace) :
    TangentialFiber.uniformAct (DiagonalTorus.gauge t.diag) (valAtZero t u) = valAtZero t u := by
  rw [valAtZero_apply]
  exact parallel_holonomy (parallel_projection_lowMode t u)

theorem valAtZero_a (u : TangentialTrace) (i : Fin 3) :
    (valAtZero t u).connection i ∈ axialSpace t := by
  rw [mem_axialSpace_iff, ← TangentialFiber.a_uniformAct, fixed_valAtZero]

def axialComponent : TangentialTrace →L[ℝ] axialSpace t :=
  (TangentialFiber.connectionComponent 0 ∘L valAtZero t).codRestrict _ (by simp [valAtZero_a])

def transverseComponent : TangentialTrace →L[ℝ] transverseSpace t :=
  ((ComplexAdjoint.mkL : _ →L[ℝ] _) ∘L (TangentialFiber.connectionComponent 1).prod (TangentialFiber.connectionComponent 2) ∘L valAtZero t).codRestrict _
    (by simp [ComplexAdjoint.mkL_apply, mem_transverseSpace_iff_re_im, valAtZero_a])

def spinorComponent : TangentialTrace →L[ℝ] spinorSpace t :=
  (TangentialFiber.vL ∘L valAtZero t).codRestrict _ (fun u => by
    rw [mem_spinorSpace_iff, ContinuousLinearMap.comp_apply, TangentialFiber.vL_apply,
      ← TangentialFiber.v_uniformAct, fixed_valAtZero])

def p : TangentialTrace →L[ℝ] ModeCoordinates t :=
  (axialComponent t).prod ((transverseComponent t).prod (spinorComponent t))

theorem x (u : TangentialTrace) :
    ((p t u).1 : GaugeAlgebra) = (projection t .low u 0).connection 0 := by simp [p, axialComponent, valAtZero_apply]

theorem z (u : TangentialTrace) :
    ((p t u).2.1 : ComplexAdjoint) =
      ComplexAdjoint.mk ((projection t .low u 0).connection 1) ((projection t .low u 0).connection 2) := by
  simp [p, transverseComponent, ComplexAdjoint.mkL_apply, valAtZero_apply]

theorem w (u : TangentialTrace) :
    ((p t u).2.2 : Spinor) = (projection t .low u 0).spinor := by simp [p, spinorComponent, valAtZero_apply]

theorem load_p (u : TangentialTrace) : load t (p t u) = projection t .low u 0 := by
  rw [load, x, z, w, ComplexAdjoint.re_mk, ComplexAdjoint.im_mk]
  exact TangentialFiber.ext (fun i => by rw [TangentialFiber.a_mk]; fin_cases i <;> rfl) (TangentialFiber.v_mk _ _)

theorem surjective : Function.Surjective (p t) := by
  intro d
  obtain ⟨u,hu,h⟩ := parallel_exists (fixed_load t d)
  have h' := (projection_lowMode_eq_self_iff t u).mpr hu
  refine ⟨u, Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
  · rw [x, h', h, load, TangentialFiber.a_mk]
    rfl
  · simp [z, h', h, load]
  · rw [w, h', h, load, TangentialFiber.v_mk]

theorem kernel {u v : TangentialTrace} (h : p t u = p t v) :
    projection t .low u = projection t .low v := by
  apply TangentialTrace.ext
  intro y
  obtain ⟨_,hg⟩ := parallel_transport_exists t y
  rw [hg _ (parallel_projection_lowMode t u), hg _ (parallel_projection_lowMode t v),
    ← load_p, h, load_p]

theorem p_proj (u : TangentialTrace) : p t (projection t .low u) = p t u := by
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · simp [x]
  · simp [z]
  · simp [w]

end Identify

open Identify

public theorem exists_lowModeCoord :
    ∃ (p : TangentialTrace →L[ℝ] LowModes.ModeCoordinates t) (i : LowModes.ModeCoordinates t →L[ℝ] TangentialTrace),
      (∀ v, p (i v) = v) ∧ (∀ u, i (p u) = projection t .low u) ∧
      (∀ u, ((p u).1 : GaugeAlgebra) = (projection t .low u 0).connection 0) ∧
      (∀ u, ((p u).2.1 : ComplexAdjoint) =
        ComplexAdjoint.mk ((projection t .low u 0).connection 1) ((projection t .low u 0).connection 2)) ∧
      (∀ u, ((p u).2.2 : Spinor) = (projection t .low u 0).spinor) := by
  obtain ⟨g,h⟩ := (p t).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (surjective t))
  have hg (d) : p t (g d) = d := LinearMap.congr_fun h d
  refine ⟨p t, projection t .low ∘L g.toContinuousLinearMap, ?_, ?_, x t, z t, w t⟩
  · intro d
    change p t (projection t .low (g d)) = d
    rw [p_proj, hg]
  · intro u
    exact kernel t (hg (p t u))

end Yamabe.TorusCap.LowModeAnalysis

end
end OAI

namespace OAI

set_option autoImplicit false

namespace Yamabe.TorusCap.TangentialTrace
open Yamabe.Monopole

public theorem exists_lowModeCoord (t : TorusAngles) :
    ∃ (p : TangentialTrace →L[ℝ] LowModes.ModeCoordinates t) (i : LowModes.ModeCoordinates t →L[ℝ] TangentialTrace),
      (∀ v, p (i v) = v) ∧ (∀ u, i (p u) = projection t .low u) ∧
      (∀ u, ((p u).1 : GaugeAlgebra) = (projection t .low u 0).connection 0) ∧
      (∀ u, ((p u).2.1 : ComplexAdjoint) =
        ComplexAdjoint.mk ((projection t .low u 0).connection 1) ((projection t .low u 0).connection 2)) ∧
      (∀ u, ((p u).2.2 : Spinor) = (projection t .low u 0).spinor) :=
  LowModeAnalysis.exists_lowModeCoord t

end Yamabe.TorusCap.TangentialTrace

end OAI

namespace OAI

set_option autoImplicit false

public noncomputable section

namespace Yamabe.TorusCap.TangentialTrace
open Yamabe.Monopole

variable (t : TorusAngles)

def lowModeCoord : TangentialTrace →L[ℝ] LowModes.ModeCoordinates t := (exists_lowModeCoord t).choose

def lowModeIncl : LowModes.ModeCoordinates t →L[ℝ] TangentialTrace :=
    (exists_lowModeCoord t).choose_spec.choose

@[simp] theorem lowModeCoord_lowModeIncl (v : LowModes.ModeCoordinates t) :
    lowModeCoord t (lowModeIncl t v) = v :=
  (exists_lowModeCoord t).choose_spec.choose_spec.1 v

@[simp] theorem lowModeIncl_lowModeCoord (u : TangentialTrace) :
    lowModeIncl t (lowModeCoord t u) = projection t .low u :=
  (exists_lowModeCoord t).choose_spec.choose_spec.2.1 u

@[simp] theorem projection_lowMode_lowModeIncl (v : LowModes.ModeCoordinates t) :
    projection t .low (lowModeIncl t v) = lowModeIncl t v := by
  rw [← lowModeIncl_lowModeCoord, lowModeCoord_lowModeIncl]

@[simp] theorem lowModeCoord_projection_lowMode (u : TangentialTrace) :
    lowModeCoord t (projection t .low u) = lowModeCoord t u := by
  rw [← lowModeIncl_lowModeCoord, lowModeCoord_lowModeIncl]

theorem lowModeCoord_axialProjection (u : TangentialTrace) :
    ((lowModeCoord t u).1 : GaugeAlgebra) = (projection t .low u 0).connection 0 :=
  (exists_lowModeCoord t).choose_spec.choose_spec.2.2.1 u

theorem lowModeCoord_transverseProjection (u : TangentialTrace) :
    ((lowModeCoord t u).2.1 : ComplexAdjoint) =
      ComplexAdjoint.mk ((projection t .low u 0).connection 1) ((projection t .low u 0).connection 2) :=
  (exists_lowModeCoord t).choose_spec.choose_spec.2.2.2.1 u

theorem lowModeCoord_spinorProjection (u : TangentialTrace) :
    ((lowModeCoord t u).2.2 : Spinor) = (projection t .low u 0).spinor :=
  (exists_lowModeCoord t).choose_spec.choose_spec.2.2.2.2 u

end Yamabe.TorusCap.TangentialTrace

end

end OAI
