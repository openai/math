module

public import OAI.Yamabe.Manifolds.LaplacianOperators
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.SmoothAt.SecondDifferential
import OAI.Yamabe.Manifolds.Gram.Trace
import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace OAI

/-!
# Sign at a local maximum
-/

public section
noncomputable section
open Filter Set Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

private theorem deriv_deriv_nonpos_of_max {f : ℝ → ℝ} {x : ℝ}
    (hm : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hm' := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have h : f =ᶠ[𝓝 x] fun _ => f x :=
    (show ∀ᶠ y in 𝓝 x, f y ≤ f x from hm).mp
      ((show ∀ᶠ y in 𝓝 x, f x ≤ f y from hm').mono fun _ hle hge => hge.antisymm hle)
  simp [h.deriv.deriv_eq] at hp

private theorem fderiv_fderiv_nonpos_of_max
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hm : IsLocalMax f x) (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ f) x
  · let p (t : ℝ) := x + t • v
    have hx : p 0 = x := by simp [p]
    have hp (t) : HasDerivAt p v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have ht : Tendsto p (𝓝 0) (𝓝 x) := hx ▸ (hp 0).continuousAt
    have h : IsLocalMax (f ∘ p) 0 := by
      change ∀ᶠ t in 𝓝 0, f (p t) ≤ f (p 0)
      rw [hx]
      exact ht.eventually hm
    have hc : ContinuousAt (f ∘ p) 0 :=
      hf.self_of_nhds.continuousAt.comp_of_eq (hp 0).continuousAt hx
    let L := ContinuousLinearMap.apply ℝ ℝ v
    have he : deriv (f ∘ p) =ᶠ[𝓝 0] ⇑L ∘ (fderiv ℝ f ∘ p) :=
      (ht.eventually hf).mono fun t hfd => (hfd.hasFDerivAt.comp_hasDerivAt t (hp t)).deriv
    have ha := deriv_deriv_nonpos_of_max h hc
    rw [he.deriv_eq, (L.hasFDerivAt.comp_hasDerivAt 0
      (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp 0) hx.symm)).deriv] at ha
    exact ha
  · simp [fderiv_zero_of_not_differentiableAt hd]

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
  {g : Riemannian X} {x : X} {f : X → ℝ}

omit [FiniteDimensional ℝ E] in
theorem hessian_in_coord
    (hi : Inside x) (hf : SmoothAt 1 f x) (u v : E) :
    hessian g f x u v =
      fderiv ℝ (fderiv ℝ (f ∘ inverseCoord x)) (coord x x) u v -
      diff f x (g.leviCivita x u v) := by
  rw [hessian_eq_derivativeOneForm, ← diff_tangentBundle_hessian hf hi]
  unfold Bundle.derivativeOneForm Bundle.derivativeOneFormWithin Bundle.covariantDerivativeWithin
  rw [add_apply, add_apply, sub_eq_add_neg]
  congr 1
  change (VectorConnection.hom g.leviCivita 0 x u (diff f x)) v = _
  simp [VectorConnection.hom]

omit [FiniteDimensional ℝ E] in
private theorem coord_max (hi : Inside x) (hm : IsLocalMax f x) :
    IsLocalMax (f ∘ inverseCoord x) (coord x x) := by
  change ∀ᶠ y in 𝓝 (coord x x), f (inverseCoord x y) ≤ f (inverseCoord x (coord x x))
  rw [inverseCoord_coord_self, ← nhdsWithin_eq_nhds.mpr hi]
  exact (tendsto_inverseCoord x).eventually hm

omit [FiniteDimensional ℝ E] in
theorem diff_zero_of_max (hi : Inside x) (hm : IsLocalMax f x) : diff f x = 0 := by
  rw [diff, diffWithin, leafTargetOn_univ, fderivWithin_of_mem_nhds hi]
  exact (coord_max hi hm).fderiv_eq_zero

omit [FiniteDimensional ℝ E] in
theorem hessian_nonpos
    (hi : Inside x) (hf : SmoothAt 1 f x) (hm : IsLocalMax f x) (v : E) :
    hessian g f x v v ≤ 0 := by
  rw [hessian_in_coord hi hf, diff_zero_of_max hi hm, zero_apply, sub_zero]
  refine fderiv_fderiv_nonpos_of_max (coord_max hi hm) ?_ v
  have hc : SmoothAt 1 (f ∘ inverseCoord x) (coord x x) :=
    (SmoothWithin.comp_inverseCoord hf).smoothAt (leafTargetOn_univ x ▸ hi)
  exact hc.eventually.mono fun _ h => h.contDiffAt.differentiableAt (by norm_num)

/-- Sign at a local maximum. Only C¹ needed with our derivative convention
on nonsmooth inputs. -/
theorem laplacian_nonpos
    (hi : Inside x) (hg : IsGram (g x))
    (hf : SmoothAt 1 f x) (hm : IsLocalMax f x) :
    laplacian g f x ≤ 0 := by
  have h := hg.trace_le (C := 0) (hessian_nonpos (g := g) hi hf hm)
  rw [map_zero] at h
  exact h

end Yamabe.Manifolds

end

end

end OAI
