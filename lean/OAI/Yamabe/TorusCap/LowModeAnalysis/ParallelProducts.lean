module

public import OAI.Yamabe.TorusCap.LowModeAnalysis.Parallel
public import OAI.Yamabe.TorusCap.FullTrace.Identities
import OAI.Yamabe.TorusCap.TangentialFiber.Isometry

namespace OAI

/-! Parallel products; pointwise bounds for soft projection. -/

set_option autoImplicit false

namespace Yamabe.TorusCap.LowModeAnalysis
open Yamabe.Monopole Yamabe.Manifolds TangentialTrace MeasureTheory
open scoped InnerProductSpace

public theorem parallel_apply₂ (F : TangentialFiber → TangentialFiber → TangentialFiber)
    (hF : ∀ g x y, F (TangentialFiber.uniformAct g x) (TangentialFiber.uniformAct g y) = TangentialFiber.uniformAct g (F x y))
    {t : TorusAngles} {u v : TangentialTrace} (hu : Parallel t u) (hv : Parallel t v) :
    ∃ s : TangentialTrace, Parallel t s ∧ ∀ y, s y = F (u y) (v y) := by
  have h : TangentialFiber.uniformAct (DiagonalTorus.gauge t.diag) (F (u 0) (v 0)) = F (u 0) (v 0) := by
    rw [← hF, parallel_holonomy hu, parallel_holonomy hv]
  obtain ⟨s,hs,h0⟩ := parallel_exists h
  refine ⟨s,hs, fun y => ?_⟩
  obtain ⟨_,hg⟩ := parallel_transport_exists t y
  rw [hg s hs, hg u hu, hg v hv, h0, hF]

public theorem integral_inner_apply₂ (F : TangentialFiber → TangentialFiber → TangentialFiber)
    (hF : ∀ g x y, F (TangentialFiber.uniformAct g x) (TangentialFiber.uniformAct g y) = TangentialFiber.uniformAct g (F x y))
    {t : TorusAngles} {u v : TangentialTrace} (hu : Parallel t u) (hv : Parallel t v)
    {w : TangentialTrace} (hw : projection t .low w = 0) :
    (∫ y, ⟪F (u y) (v y), w y⟫_ℝ) = 0 := by
  obtain ⟨s,hs,h⟩ := LowModeAnalysis.parallel_apply₂ F hF hu hv
  have H := l2inner_projection t .low s w
  rw [(projection_lowMode_eq_self_iff t s).mpr hs, hw] at H
  simpa only [h, TangentialTrace.zero_apply, inner_zero_right, integral_zero] using H

private theorem integral_const_torus (c : ℝ) : (∫ _ : Tor3, c) = c := by
  simp [Measure.real, volume_pi, Measure.pi_univ, AddCircle.measure_univ]

private theorem it {f : Tor3 → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem norm_const {t : TorusAngles} {p : TangentialTrace} (hp : Parallel t p) (y : Tor3) :
    ‖p y‖ = ‖p 0‖ := by
  obtain ⟨_,hg⟩ := parallel_transport_exists t y
  rw [hg p hp, TangentialFiber.norm_uniformAct]

public theorem norm_sq_proj_lowMode_le (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    ‖projection t .low u y‖ ^ 2 ≤ ∫ z, ‖u z‖ ^ 2 := by
  let p := projection t .low u
  have hp : Parallel t p := parallel_projection_lowMode t u
  have ip : (∫ z, ⟪p z, p z⟫_ℝ) = ‖p y‖ ^ 2 := by
    have h (z) : ⟪p z, p z⟫_ℝ = ‖p y‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_const hp y, norm_const hp z]
    simp_rw [h]; exact integral_const_torus _
  have iup : (∫ z, ⟪u z, p z⟫_ℝ) = ‖p y‖ ^ 2 := by
    have h := l2inner_projection t .low u p
    rw [(projection_lowMode_eq_self_iff t p).mpr hp] at h
    exact h.symm.trans ip
  have i₁ := (it (u.continuous.inner p.continuous)).const_mul 2
  have i₂ := it (p.continuous.inner p.continuous)
  have i₃ := it (u.continuous.norm.pow 2)

  calc
    ‖p y‖ ^ 2 = ∫ z, 2 * ⟪u z, p z⟫_ℝ - ⟪p z, p z⟫_ℝ := by
      rw [integral_sub i₁ i₂, integral_const_mul, ip, iup]
      ring
    _ ≤ _ := by
      refine integral_mono (i₁.sub i₂) i₃ (fun z => ?_)
      change 2 * ⟪_, _⟫_ℝ - _ ≤ _
      rw [real_inner_self_eq_norm_sq]
      linarith only [norm_sub_sq_real (u z) (p z), sq_nonneg ‖u z - p z‖]

public theorem norm_proj_lowMode_le (t : TorusAngles) (u : TangentialTrace) {c : ℝ}
    (hu : ∀ y, ‖u y‖ ≤ c) (y : Tor3) :
    ‖projection t .low u y‖ ≤ c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hu y)
  refine (sq_le_sq₀ (norm_nonneg _) hc).mp ((norm_sq_proj_lowMode_le t u y).trans ?_)
  calc
    _ ≤ (∫ _ : Tor3, c ^ 2) :=
      integral_mono (it (u.continuous.norm.pow 2)) (integrable_const _)
        (fun z => (sq_le_sq₀ (norm_nonneg _) hc).mpr (hu z))
    _ = _ := integral_const_torus _

end Yamabe.TorusCap.LowModeAnalysis

end OAI

namespace OAI

/-! Soft products against complementary modes; pointwise bounds. -/

set_option autoImplicit false

namespace Yamabe.TorusCap.TangentialTrace
open Yamabe.Monopole Yamabe.Manifolds MeasureTheory
open scoped InnerProductSpace

public theorem parallel_apply₂ (F : TangentialFiber → TangentialFiber → TangentialFiber)
    (hF : ∀ g x y, F (TangentialFiber.uniformAct g x) (TangentialFiber.uniformAct g y) = TangentialFiber.uniformAct g (F x y))
    {t : TorusAngles} {u v : TangentialTrace} (hu : Parallel t u) (hv : Parallel t v) :
    ∃ s : TangentialTrace, Parallel t s ∧ ∀ y, s y = F (u y) (v y) :=
  LowModeAnalysis.parallel_apply₂ F hF hu hv

public theorem integral_inner_apply₂ (F : TangentialFiber → TangentialFiber → TangentialFiber)
    (hF : ∀ g x y, F (TangentialFiber.uniformAct g x) (TangentialFiber.uniformAct g y) = TangentialFiber.uniformAct g (F x y))
    {t : TorusAngles} {u v : TangentialTrace} (hu : Parallel t u) (hv : Parallel t v)
    {w : TangentialTrace} (hw : projection t .low w = 0) :
    (∫ y, ⟪F (u y) (v y), w y⟫_ℝ) = 0 :=
  LowModeAnalysis.integral_inner_apply₂ F hF hu hv hw

public theorem norm_sq_projection_lowMode_le (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    ‖projection t .low u y‖ ^ 2 ≤ ∫ z, ‖u z‖ ^ 2 :=
  LowModeAnalysis.norm_sq_proj_lowMode_le t u y

public theorem norm_projection_lowMode_le (t : TorusAngles) (u : TangentialTrace) {c : ℝ}
    (hu : ∀ y, ‖u y‖ ≤ c) (y : Tor3) :
    ‖projection t .low u y‖ ≤ c :=
  LowModeAnalysis.norm_proj_lowMode_le t u hu y

end Yamabe.TorusCap.TangentialTrace

end OAI
