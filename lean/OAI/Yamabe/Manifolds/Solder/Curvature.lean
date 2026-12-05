module

public import OAI.Yamabe.Manifolds.Bundle.ParallelCurvature
public import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
public import OAI.Yamabe.Manifolds.Riemannian.ProductMetric
public import OAI.Yamabe.Manifolds.Solder.FrameConnection
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.Solder.SolderConnection
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Alternating.Basic

namespace OAI

/-!
# Curvature, including solder formula
-/

public section

noncomputable section
namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : X} {s : Set X}
  {G : Type*} [Group G] [TopologicalSpace G] [Space G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Solder

variable [RegularModel X ⊤] [FiniteDimensional ℝ E]
  [LieGroup G] [FiniteDimensional ℝ V] [OrthogonalAction G V]
  {P : Bundle X G} {θ : Solder X V}

namespace RegularWithin

lemma curvatureWithin_leviCivitaWithin (hθ : P.SmoothSolderWithin 2 θ s x)
    (hfull : OrthogonalAction.FullLieAction G V) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (u v w : E) :
    OrthogonalAction.actionDerivative G V (P.curvatureWithin (θ.leviCivitaWithin P s) s x ![u,v]) (θ x w) =
      θ x (θ.metric.curvatureWithin s x u v w) := by
  let ρ := OrthogonalAction.rot G V
  have hp := hP.of_le (show 1 ≤ (2 : ℕ∞) by decide)
  have hA := hθ.smoothConnectionWithin_leviCivitaWithin 1 hfull hx hs hP
  rw [Riemannian.curvatureWithin_apply, ← Bundle.curvatureWithin_parallel hx hs (regular_tangentBundle X).regularWithin (hP.push ρ)
      (hθ.metric.smoothConnectionWithin_leviCivitaWithin 1 hx hs) (hA.push ρ hx hs hp) hθ.smoothSectionWithin ?_,
      Bundle.curvatureWithin_push ρ hx hs hP hA, Alternating.map_apply]
  filter_upwards [hθ.eventually (hP.push ρ), hp.eventually, eventually_mem_nhdsWithin]
    with y hy hp' hys
  exact (hy.of_le (by decide)).leviCivitaWithin_parallel hfull hys hs hp'

lemma scalarWithin {ι : Type*} [Fintype ι] (hθ : P.SmoothSolderWithin 2 θ s x)
    (hfull : OrthogonalAction.FullLieAction G V) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (e : OrthonormalBasis ι ℝ V) :
    θ.metric.scalarWithin s x =
      ∑ i, ∑ j, Gram.std V
        (OrthogonalAction.actionDerivative G V
          (P.curvatureWithin (θ.leviCivitaWithin P s) s x ![(θ x).inverse (e i), (θ x).inverse (e j)])
          (e j)) (e i) := by
  rw [Riemannian.scalarWithin_eq_sum (hθ.iso.frame e)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [metric_apply, ← hθ.curvatureWithin_leviCivitaWithin hfull hx hs hP,
      hθ.iso.self_apply_inverse, hθ.iso.self_apply_inverse]

end RegularWithin

lemma RegularAt.curvature_leviCivita (hθ : P.SmoothSolderAt 2 θ x)
    (hfull : OrthogonalAction.FullLieAction G V)
    (hP : P.RegularAt 2 x) (u v w : E) :
    OrthogonalAction.actionDerivative G V (P.curvature (θ.leviCivita P) x ![u,v]) (θ x w) =
      θ x (θ.metric.curvature x u v w) :=
  hθ.curvatureWithin_leviCivitaWithin hfull (mem_univ _) uniqueDiffOnLeaves_univ hP u v w

lemma RegularAt.scalar {ι : Type*} [Fintype ι] (hθ : P.SmoothSolderAt 2 θ x)
    (hfull : OrthogonalAction.FullLieAction G V)
    (hP : P.RegularAt 2 x) (e : OrthonormalBasis ι ℝ V) :
    θ.metric.scalar x =
      ∑ i, ∑ j, Gram.std V
        (OrthogonalAction.actionDerivative G V
          (P.curvature (θ.leviCivita P) x ![(θ x).inverse (e i), (θ x).inverse (e j)])
          (e j)) (e i) :=
  hθ.scalarWithin hfull (mem_univ _) uniqueDiffOnLeaves_univ hP e

end Solder

end Yamabe.Manifolds

end

end

end OAI
