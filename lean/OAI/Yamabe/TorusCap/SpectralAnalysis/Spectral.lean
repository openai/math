module

public import OAI.Yamabe.TorusCap.FourierBlock
public import OAI.Yamabe.TorusCap.TangentialTrace.Components
public import OAI.Yamabe.TorusCap.Spectrum.ModeMultipliers
import OAI.Yamabe.TorusCap.BoundaryFieldSliceCalculus
import OAI.Yamabe.Boundary.TraceRegular
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
# Spectral projections as multipliers
-/

namespace Yamabe.TorusCap.SpectralAnalysis
public noncomputable section

open Monopole Manifolds Sobolev OAI.Yamabe.Boundary Spectrum
open Gauge (gaugeOrder)
open TangentialTrace (SpectralComponent projection grad energyB)
open FullTrace (plus minus lowMode ofTan tan reflect)
open scoped RealInnerProductSpace Topology NormedInstances

set_option maxSynthPendingDepth 8

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma trace_smooth (u : Trace (gaugeOrder+1) E) : Smooth 1 u.eval := by
  have hp : Smooth 1 (fun y : Tor3 => (u, y)) := smooth_const.prodMk smooth_id
  have h : 1 + 2 < gaugeOrder + 1 := by simp [gaugeOrder, Gauge.baseOrder_eq]
  exact (Trace.smooth_eval_joint (E := E) h).comp (f := fun y => (u, y)) hp

lemma cf_zero {f : Tor3 → E} (hf : Continuous f) :
    (∀ y, f y = 0) ↔ ∀ k, cfPair f k = 0 := by
  constructor
  · intro h k
    rw [show f = 0 from funext h, cfPair_zero]
  · intro h
    exact congrFun (cfPair_ext hf (continuous_zero : Continuous (0 : Tor3 → E))
      (fun k => (h k).trans (cfPair_zero k).symm))

lemma cf_eigen {f g : Tor3 → E} (hf : Continuous f) (hg : Continuous g) (μ : ℝ) :
    (∀ y, f y = μ • g y) ↔ ∀ k, cfPair f k = μ • cfPair g k := by
  constructor
  · intro h k
    rw [show f = μ • g from funext h, cfPair_smul]
  · intro h
    exact congrFun (cfPair_ext hf (hg.const_smul μ)
      (fun k => (h k).trans (cfPair_smul μ g k).symm))

end

lemma tr_smooth (u : TangentialTrace) : Smooth 1 u := trace_smooth (TangentialTrace.coeTrace u)

lemma continuous_ft (u : FullTrace) : Continuous u.eval :=
  u.continuous_eval TangentialTrace.ord

lemma cf_ft (u : FullTrace) (k) : cfPair u.eval k = Modes.block k u :=
  cfPair_eval TangentialTrace.ord u k

lemma continuous_nabla (t i) (u : TangentialTrace) : Continuous (nablaTangentialFiber t i u) :=
  (continuous_sliceDerivative (tr_smooth u) i).add ((TangentialFiber.adjoint _).continuous.comp u.continuous)

lemma continuous_div (t) (u : TangentialTrace) : Continuous (boundaryDiv t u) := by
  unfold boundaryDiv
  simp_rw [← TangentialFiber.connectionComponent_apply]
  exact continuous_finsetSum _ fun i _ => (TangentialFiber.connectionComponent i).continuous.comp (continuous_nabla t i u)

lemma continuous_B (t) (u : TangentialTrace) : Continuous (boundaryHessian t u) :=
  continuous_finsetSum _ fun i _ => (TangentialFiber.sym i).continuous.comp (continuous_nabla t i u)

lemma continuous_D (t) (u : FullTrace) : Continuous (BoundaryFiber.boundaryHessian t u.eval) :=
  BoundaryFiber.continuous_boundaryHessian (trace_smooth u) t

lemma cf_B (t) (u : TangentialTrace) (k) :
    cfPair (boundaryHessian t u) k = hessianBlock t k (TangentialTrace.block k u) := by
  rw [cfPair_boundaryHessian (tr_smooth u), TangentialTrace.cfPair_eq_block]

lemma cf_D (t) (u : FullTrace) (k) :
    cfPair (BoundaryFiber.boundaryHessian t u.eval) k = BoundaryFiber.hessianBlock t k (Modes.block k u) := by
  rw [BoundaryFiber.cfPair_boundaryHessian (trace_smooth u), cf_ft]

lemma tr_eigen (t) (u : TangentialTrace) (μ : ℝ) :
    (∀ y, boundaryHessian t u y = μ • u y) ↔
      ∀ k, hessianBlock t k (TangentialTrace.block k u) = μ • TangentialTrace.block k u := by
  simp only [cf_eigen (continuous_B t u) u.continuous μ, cf_B, TangentialTrace.cfPair_eq_block]

lemma ft_eigen (t) (u : FullTrace) (μ : ℝ) :
    (∀ y, BoundaryFiber.boundaryHessian t u.eval y = μ • u.eval y) ↔
      ∀ k, BoundaryFiber.hessianBlock t k (Modes.block k u) = μ • Modes.block k u := by
  simp only [cf_eigen (continuous_D t u) (continuous_ft u) μ, cf_D, cf_ft]

def tr_modes : ModeDescription TangentialTrace.block :=
  ⟨_, TangentialTrace.coeTrace, TangentialTrace.inner_coeTrace, fun _ _ => rfl⟩

def ft_modes : ModeDescription (Modes.block : _ → FullTrace →L[ℝ] CoefficientPair BoundaryFiber) :=
  ⟨_, .refl .., fun _ _ => rfl, fun _ _ => rfl⟩

def tr_dec (t) : Decomposition TangentialTrace.block (hessianBlock t) :=
  Classical.choice (tr_modes.decomp (hessianBlock_symm t) (hessianBlock_swap t))

def ft_dec (t) : Decomposition (Modes.block : _ → FullTrace →L[ℝ] CoefficientPair BoundaryFiber)
    (BoundaryFiber.hessianBlock t) :=
  Classical.choice (ft_modes.decomp (BoundaryFiber.hessianBlock_symm t) (BoundaryFiber.hessianBlock_swap t))

lemma tr_eq (t s) : TangentialTrace.spectral t s = (tr_dec t).pi s := by
  unfold TangentialTrace.spectral
  simp_rw [tr_eigen]
  exact (tr_dec t).intrinsic s

lemma ft_eq (t s) : FullTrace.spectral t s = (ft_dec t).pi s := by
  unfold FullTrace.spectral
  simp_rw [ft_eigen]
  exact (ft_dec t).intrinsic s

lemma block_tr (t s k u) :
    TangentialTrace.block k (TangentialTrace.spectral t s u) = spectralProjection (hessianBlock t k) s (TangentialTrace.block k u) := by
  rw [tr_eq, (tr_dec t).block]

lemma block_ft (t s k u) :
    Modes.block k (FullTrace.spectral t s u) =
      spectralProjection (BoundaryFiber.hessianBlock t k) s (Modes.block k u) := by
  rw [ft_eq, (ft_dec t).block]

lemma proj_pos_eigen {t : TorusAngles} {u : TangentialTrace} {μ : ℝ}
    (hu : ∀ y, boundaryHessian t u y = μ • u y) :
    projection t .positive u = if 0 < μ then u else 0 := by
  classical
  rw [TangentialTrace.projection_pos_def, tr_eq, (tr_dec t).eigen ((tr_eigen t u μ).mp hu)]
  simp only [Set.mem_Ioi]

lemma proj_neg_eigen {t : TorusAngles} {u : TangentialTrace} {μ : ℝ}
    (hu : ∀ y, boundaryHessian t u y = μ • u y) :
    projection t .negative u = if μ < 0 then u else 0 := by
  classical
  rw [TangentialTrace.projection_neg_def, tr_eq, (tr_dec t).eigen ((tr_eigen t u μ).mp hu)]
  simp only [Set.mem_Iio]

end
end Yamabe.TorusCap.SpectralAnalysis

end OAI
