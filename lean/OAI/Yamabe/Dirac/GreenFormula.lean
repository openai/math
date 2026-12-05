module
public import OAI.Yamabe.Dirac.LeviCivita
public import OAI.Yamabe.Dirac.Covariance
public import OAI.Yamabe.Manifolds.LaplacianOperators
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.IsGram.EndomorphismTrace
import Mathlib.Analysis.LocallyConvex.SeparatingDual

namespace OAI

/-!
# Green identity as a pointwise divergence equation
-/

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable
  {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type} [TopologicalSpace X] [Space X] [Model X F]
  {rot : K →G (E ≃L[ℝ] E)}
  {ρ : K →G (S ≃L[ℝ] S)} {τ : K →G (T ≃L[ℝ] T)}
  {σ : E →L[ℝ] S →L[ℝ] T}
  {ς : E →L[ℝ] T →L[ℝ] S}
  {P : Bundle X K} {A : Connection X K} {θ : Solder X E} {s : Set X} {x : X}
  [RegularModel X ⊤]

open ContinuousLinearMap

omit [LieGroup K] [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
/-- Closing the formula for the derivative of the current. -/
private theorem trace_current {g : Gram S} {h : Gram T}
    (ha : AdjointSymbols rot ρ τ σ ς g h) {θ : F →L[ℝ] E} (hi : θ.IsInvertible)
    {L : F →L[ℝ] F} {a : F →L[ℝ] S} {b : F →L[ℝ] T} {u : S} {v : T}
    (he : ∀ z, L z = θ.inverse (current σ h (a z) v + current σ h u (b z))) :
    LinearMap.trace ℝ F L.toLinearMap =
      h (contract σ θ a) v - g u (contract ς θ b) := by
  let c := stdOrthonormalBasis ℝ E
  have hθ := IsGramIso.of_pull (Gram.std E) hi
  have hf := hθ.frame c
  rw [← hf.isGram.trace_comp, hf.trace, contract_apply_sum c, contract_apply_sum c,
    map_sum, sum_apply, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comp_apply, hf.isGram.symm, he, hθ.inverse.map, map_add,
    gram_current, gram_current, ha.skew (c i) u, sub_eq_add_neg]

omit [FiniteDimensional ℝ F] in
/-- Differentiate the unsoldered current. It is built from a parallel
tensor by applying to u, v, hence just the Leibniz rule. -/
private theorem cov_current {g : Gram S} {h : Gram T}
    (ha : AdjointSymbols rot ρ τ σ ς g h)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x)
    (A : Connection X K)
    {u : X → S} {v : X → T}
    (hu : (P.push ρ).SmoothSectionWithin 1 u s x)
    (hv : (P.push τ).SmoothSectionWithin 1 v s x)
    (hc : ((P.push ρ).hom ((P.push τ).hom (P.push rot))).SmoothSectionWithin 1
      (fun _ ↦ current σ h) s x)
    (z : F) :
    (P.push rot).covariantDerivativeWithin (Connection.push rot A)
      (fun y ↦ current σ h (u y) (v y)) s x z =
      current σ h ((P.push ρ).covariantDerivativeWithin (Connection.push ρ A) u s x z) (v x) +
      current σ h (u x) ((P.push τ).covariantDerivativeWithin (Connection.push τ A) v s x z) := by
  have hpt := hP.push τ
  have hpr := hP.push rot
  rw [Bundle.covariantDerivativeWithin_apply hx hs hpt.self hpr.self (hc.clm_apply hu) hv (Connection.push τ A),
    Bundle.covariantDerivativeWithin_apply hx hs (hP.push ρ).self (hpt.hom hpr).self hc hu (Connection.push ρ A),
    Bundle.covariantDerivativeWithin_equiv₂ P A ρ τ rot s _ ha.current_equiv,
    Pi.zero_apply, zero_apply, zero_apply, zero_add]

/-- Green identity. Any vector field satisfying the flux identity on s
equals the canonical current there. -/
theorem AdjointSymbols.green {g : Gram S} {h : Gram T}
    (ha : AdjointSymbols rot ρ τ σ ς g h)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x)
    (hθ : Solder.RegularWithin (P.push rot) 1 θ s x)
    (hlc : LeviCivitaCompatibleWithin rot θ P A s x)
    {u : X → S} {v : X → T}
    (hu : (P.push ρ).SmoothSectionWithin 1 u s x)
    (hv : (P.push τ).SmoothSectionWithin 1 v s x)
    (J : X → F)
    (hJ : ∀ y ∈ s, ∀ ξ : F →L[ℝ] ℝ,
      ξ (J y) = h (principalSymbol σ θ y ξ (u y)) (v y)) :
    divergenceWithin θ.metric J s x =
      h (operatorWithin σ θ ρ P A u s x) (v x) -
        g (u x) (operatorWithin ς θ τ P A v s x) := by
  have hc : ((P.push ρ).hom ((P.push τ).hom (P.push rot))).SmoothSectionWithin 1
      (fun _ ↦ current σ h) s x :=
    Bundle.smoothSectionWithin_intertwiner₂ (fun y ↦ ha.current_equiv (P.frame x y))
  have hi := hθ.2.self_of_nhdsWithin (mem_insert _ _)
  have he : J =ᶠ[𝓝[s] x] fun y ↦ (θ y).inverse (current σ h (u y) (v y)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun ξ ↦ by
      rw [hJ y hy, current_flux]
  unfold divergenceWithin operatorWithin
  apply trace_current ha hi
  intro z
  rw [Bundle.covariantDerivativeWithin_congr hx rfl he,
    Bundle.covariantDerivativeWithin_apply hx hs (hP.push rot).self (tangentBundle_frame_self x)
      (hθ.1.clm_inverse hi) ((hc.clm_apply hu).clm_apply hv) (Connection.push rot A),
    hlc.inverse hx hs hP.self hθ,
    zero_apply, zero_apply, zero_add,
    cov_current ha hx hs hP A hu hv hc]

end Yamabe.Dirac

end
end
end OAI
