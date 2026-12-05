module

public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.ChartCalculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Riemannian.Compatibility
import OAI.Yamabe.Manifolds.Bundle.Isometries
import OAI.Yamabe.Manifolds.LaplacianMaximum
import OAI.Yamabe.Manifolds.LaplacianProduct
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.SmoothVariants

namespace OAI

/-!
# Orthogonal representations

For an invariant inner product, specialize the compatibility-based Laplace
identities to associated bundles.
-/

public section
noncomputable section
open Filter Set Topology
open scoped Yamabe.NormedInstances RealInnerProductSpace
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {X E V : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
  [NormedAddCommGroup V]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Bundle X G} {g : Riemannian X} {s : Set X} {x : X}
  {ρ : G →G (V ≃L[ℝ] V)}
  (hi : ∀ a v w, ⟪ρ a v, ρ a w⟫ = ⟪v, w⟫)
  {v : X → V}

include hi

omit [LieGroup G] [FiniteDimensional ℝ V] in
private theorem smoothFiberMetricWithin_std_invariant : (P.push ρ).SmoothFiberMetricWithin 1
    (fun _ => Gram.std V) s x :=
  Bundle.smoothFiberMetricWithin_of_invariant (.std V) (.of_forall fun y => hi (P.frame x y))

omit hi [TopologicalSpace X] [Space X] [FiniteDimensional ℝ V] in
private theorem sqnorm_gram :
    (fun x => ‖v x‖^2) = (fun x => Gram.std V (v x) (v x)) :=
  funext fun x => (real_inner_self_eq_norm_sq (v x)).symm

omit [FiniteDimensional ℝ E] in
@[aos A] theorem Bundle.diffWithin_norm_sq
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hP : P.RegularWithin 1 s x) (A : Connection X G)
    (hv : (P.push ρ).SmoothSectionWithin 1 v s x) (u : E) :
    diffWithin (fun x => ‖v x‖^2) s x u =
      2 * ⟪v x, (P.push ρ).covariantDerivativeWithin (Connection.push ρ A) v s x u⟫ := by
  rw [sqnorm_gram, Bundle.diffWithin_pair_self hs hx (hP.push ρ)
    (smoothFiberMetricWithin_std_invariant hi).1 (.std V)
    (congrFun (P.covariantDerivativeWithin_gram_equiv A ρ s (Gram.std V) hi) x) hv]
  rfl

/-- Laplacian of squared norm, orthogonal representation. -/
@[aos A] theorem Bundle.laplacianWithin_norm_sq
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hP : P.RegularWithin 2 s x) {A : Connection X G} (hA : P.SmoothConnectionWithin 1 A s x)
    (hv : (P.push ρ).SmoothSectionWithin 2 v s x) :
    laplacianWithin g (fun x => ‖v x‖^2) s x =
      2 * (⟪v x, (P.push ρ).laplacianWithin g (Connection.push ρ A) v s x⟫ +
        (g x).hom (Gram.std V)
          ((P.push ρ).covariantDerivativeWithin (Connection.push ρ A) v s x)
          ((P.push ρ).covariantDerivativeWithin (Connection.push ρ A) v s x)) := by
  rw [sqnorm_gram]
  exact Bundle.laplacianWithin_pair_self hs hx (hP.push ρ)
    (hA.push ρ hx hs (hP.of_le (by decide))) (smoothFiberMetricWithin_std_invariant hi)
    (.of_eq (P.covariantDerivativeWithin_gram_equiv A ρ s (Gram.std V) hi)) hv

omit hi in
/-- Sign of the Laplacian paired with the section at an interior local
maximum of its norm, for an orthogonal representation. -/
theorem Bundle.laplacian_inner_nonpos_of_isLocalMax
    (hρ : ∀ a v, ‖ρ a v‖ = ‖v‖) (hi : Inside x)
    (hP : P.RegularAt 2 x) (hg : g.SmoothMetricAt 1 x)
    {A : Connection X G} (hA : P.SmoothConnectionAt 1 A x)
    (hv : (P.push ρ).SmoothSectionAt 2 v x) (hm : IsLocalMax (fun y => ‖v y‖) x) :
    ⟪v x, (P.push ρ).laplacian g (Connection.push ρ A) v x⟫ ≤ 0 := by
  have he (a : G) (v w : V) : ⟪ρ a v, ρ a w⟫ = ⟪v, w⟫ :=
    (show V ≃ₗᵢ[ℝ] V from ⟨(ρ a).toLinearEquiv, hρ a⟩).inner_map_map v w
  have hn := laplacian_nonpos hi hg.isGram
    ((hv.norm_sq (P.isometric_push hρ)).of_le (by decide))
    (Eventually.mono hm fun _ hy => pow_le_pow_left₀ (norm_nonneg _) hy 2)
  rw [Bundle.laplacian_norm_sq he hP hA hv] at hn
  exact (le_add_of_nonneg_right ((hg.isGram.hom (.std V)).nonneg _)).trans
    (nonpos_of_mul_nonpos_right hn (by norm_num))

end Yamabe.Manifolds

end

end

end OAI
