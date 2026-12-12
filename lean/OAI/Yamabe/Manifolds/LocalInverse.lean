module

public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
import OAI.Yamabe.Manifolds.Space.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach

/-!
Invertibility of the derivative of a smooth map between Banach spaces gives a local
diffeomorphism.
-/

namespace OAI

namespace Yamabe.Manifolds
open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] {n : ℕ∞} {f : E → F} {x : E}

public theorem SmoothAt.localDiffeomorphismAt_of_equiv_fderiv (h : SmoothAt n f x) (hn : 1 ≤ n)
    {D : E ≃L[ℝ] F} (hd : fderiv ℝ f x = D) :
    LocalDiffeomorphismAt n f x := by
  have hn' : 1 ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  have hn'' := (zero_lt_one.trans_le hn').ne'
  have ha : HasFDerivAt f (D : E →L[ℝ] F) x := by
    rw [← hd]
    exact (h.contDiffAt.differentiableAt hn'').hasFDerivAt
  let e := h.contDiffAt.toOpenPartialHomeomorph f ha hn''
  have hx : x ∈ e.source := h.contDiffAt.mem_toOpenPartialHomeomorph_source ha hn''
  refine ⟨e.symm, h, SmoothAt.of_eventually_contDiffAt ?_, e.eventually_left_inverse hx,
    e.eventually_right_inverse (e.map_source hx)⟩
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
  have he : ∀ᶠ y in 𝓝 x, fderiv ℝ f y ∈ Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) :=
    (h.contDiffAt.continuousAt_fderiv hn'')
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨D, hd.symm⟩)
  filter_upwards [e.open_target.eventually_mem (e.map_source hx),
    ht.eventually he, ht.eventually h.eventually] with z hz ⟨L,hL⟩ hs
  have hd' : HasFDerivAt f (L : E →L[ℝ] F) (e.symm z) := by
    rw [hL]
    exact (hs.contDiffAt.differentiableAt hn'').hasFDerivAt
  exact e.contDiffAt_symm hz hd' hs.contDiffAt

public theorem SmoothAt.localDiffeomorphismAt_of_bijective_fderiv [CompleteSpace F]
    (h : SmoothAt n f x) (hn : 1 ≤ n)
    (hb : Function.Bijective (fderiv ℝ f x)) :
    LocalDiffeomorphismAt n f x :=
  h.localDiffeomorphismAt_of_equiv_fderiv hn (D := ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)) rfl

end Yamabe.Manifolds

end OAI
