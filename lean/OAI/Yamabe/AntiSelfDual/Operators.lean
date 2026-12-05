module

public import OAI.Yamabe.AntiSelfDual.DiracBlock
public import OAI.Yamabe.Monopole.SpinForms
public import OAI.Yamabe.Dirac.LeviCivitaDef
public import OAI.Yamabe.Manifolds.Bundle.FormCovariantDerivative
import OAI.Yamabe.AntiSelfDual.Algebra
import OAI.Yamabe.Dirac.SymbolAlgebra
import OAI.Yamabe.Manifolds.Bundle.ConnectionTransport
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.Bundle.CovariantExterior
import OAI.Yamabe.Manifolds.BundleTangentRegularity

namespace OAI

/-!
# Intrinsic expressions for the anti-self-dual block

In coframe components the augmented anti-self-dual operator is a Dirac operator.
We show here that its self-dual row coincides with projected exterior
covariant differentiation in the original bundle; the geometric input
is that the coframe is parallel and the Levi-Civita connection is
torsion-free.
-/

set_option autoImplicit false
public section
namespace Yamabe.AntiSelfDual
open OperatorIdentities
open Monopole Manifolds
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {F X : Type} [TopologicalSpace X] [Space X] [Model X F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem operatorWithin_grad (θ : Solder X E4) (ρ : K →G (W ≃L[ℝ] W)) (P : Bundle X K)
    (A : Connection X K)
    (u : X → W) (s : Set X) (x : X) :
    Dirac.operatorWithin grad θ ρ P A u s x =
      -(((P.push ρ).covariantDerivativeWithin (Connection.push ρ A) u s x) ∘L (θ x).inverse) := by
  rw [Dirac.operatorWithin_apply E4.basis]
  simp only [grad_eq, Finset.sum_neg_distrib]
  exact congrArg Neg.neg
    (sum_flat ((P.push ρ).covariantDerivativeWithin (Connection.push ρ A) u s x ∘L (θ x).inverse))

theorem operatorWithin_snd (θ : Solder X E4) (r : K →G SO4) (ρ : K →G (W ≃L[ℝ] W))
    (P : Bundle X K) (A : Connection X K) (u : X → Source W) (s : Set X) (x : X) :
    (Dirac.operatorWithin symbol θ (sourceRepresentation r ρ) P A u s x).2 =
      Dirac.operatorWithin div θ (sourceRepresentation r ρ) P A u s x := by
  simp only [Dirac.operatorWithin_apply E4.basis, Prod.snd_sum, symbol_snd, div_apply]

variable [FiniteDimensional ℝ F] [RegularModel X ⊤]
variable {θ : Solder X E4} {r : K →G SO4} {ρ : K →G (W ≃L[ℝ] W)}
    {P : Bundle X K} {A : Connection X K} {a : X → F →L[ℝ] W} {s : Set X} {x : X}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin ⊤ s x)
    (hθ : Solder.RegularWithin (P.push (SO4.gl.comp r)) ⊤ θ s x)
    (hlc : Dirac.LeviCivitaCompatibleWithin (SO4.gl.comp r) θ P A s x)
    (ha : ((tangentBundle X).hom (P.push ρ)).SmoothSectionWithin 1 a s x)

local notation "L" => θ.metric.leviCivitaWithin s
local notation "Ξ" => ContinuousLinearMap.inverse (θ x)
local notation "Da" =>
  Bundle.covariantDerivativeWithin (Bundle.hom (tangentBundle X) (P.push ρ)) (VectorConnection.hom L (Connection.push ρ A)) a s x
local notation "aE" => fun y => a y ∘L ContinuousLinearMap.inverse (θ y)
local notation "DaE" =>
  Bundle.covariantDerivativeWithin (P.push (sourceRepresentation r ρ)) (Connection.push (sourceRepresentation r ρ) A) (aE) s x

include hx hs hP hθ hlc ha

/-- Compatibility of covariant derivative with coframe transport. -/
private theorem cov_frame (z : F) :
    DaE z = Da z ∘L Ξ := by
  have ht := tangentBundle_frame_self x
  have hr := (hP.push (SO4.gl.comp r)).self
  have he := (hθ.of_le (m := 1) le_top).smoothSectionWithin
  have hi := hθ.isInvertible
  unfold sourceRepresentation
  rw [Connection.push_arrowGL]
  change ((P.push (SO4.gl.comp r)).hom (P.push ρ)).covariantDerivativeWithin _ (aE) s x z = _
  rw [Bundle.covariantDerivativeWithin_comp hx hs hr ht (hP.push ρ).self ha (he.clm_inverse hi) _ L _,
    Bundle.covariantDerivativeWithin_inverse hx hs ht hr he hi]
  unfold Dirac.LeviCivitaCompatibleWithin at hlc
  rw [hlc]
  simp

private theorem alt_frame :
    (∑ i, atom (E4.basis i) (DaE (Ξ (E4.basis i)))) =
      Alternating.pull Ξ ((P.push ρ).covariantExteriorWithin (Connection.push ρ A) (fun y => Alternating.of1 (a y)) s x) := by
  -- Need torsion freeness for the metric induced by θ.
  let : OrthogonalAction K E4 := ⟨SO4.gl.comp r, orth r⟩
  have hg : θ.metric.SmoothMetricWithin 1 s x :=
    Solder.RegularWithin.metric (P := P) (hθ.of_le le_top)
  ext v
  refine (sum_atom (DaE ∘L Ξ) v).trans ?_
  change DaE (Ξ (v 0)) (v 1) - DaE (Ξ (v 1)) (v 0) =
    (P.push ρ).covariantExteriorWithin (Connection.push ρ A) (fun y => Alternating.of1 (a y)) s x (Ξ ∘ v)
  have hv : Ξ ∘ v = ![Ξ (v 0), Ξ (v 1)] := by
    ext i; fin_cases i <;> rfl
  rw [hv, Bundle.covariantExteriorWithin_of1_apply _ _ hx hs _ L,
    hg.leviCivitaWithin_symm hx hs, sub_self, map_zero, add_zero]
  rw [cov_frame hx hs hP hθ hlc ha, cov_frame hx hs hP hθ hlc ha]
  rfl

theorem operatorWithin_fst :
    (Dirac.operatorWithin symbol θ (sourceRepresentation r ρ) P A (aE) s x).1 =
      DualityComponents.plus (Alternating.pull (θ x).inverse
        ((P.push ρ).covariantExteriorWithin (Connection.push ρ A) (fun y => Alternating.of1 (a y)) s x)) := by
  rw [Dirac.operatorWithin_apply E4.basis, Prod.fst_sum,
    ← alt_frame hx hs hP hθ hlc ha, map_sum]
  exact Finset.sum_congr rfl fun _ _ => plus_atom _ _

end Yamabe.AntiSelfDual

end
end OAI
