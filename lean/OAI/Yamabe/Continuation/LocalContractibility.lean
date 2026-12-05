module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Geometry.Manifold.ChartedSpace
public import OAI.Yamabe.Continuation.PolynomialClasses
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible

namespace OAI

/-! Local contractibility helpers. -/

public section
namespace Yamabe.Continuation.RationalCohomology

open TopologicalSpace Topology Filter

theorem slc_local (X : Type*) [TopologicalSpace X]
    (h : ∀ x : X, ∃ u : Set X, IsOpen u ∧ x ∈ u ∧ StronglyLocallyContractibleSpace u) :
    StronglyLocallyContractibleSpace X where
  contractible_basis x := by
    obtain ⟨u, o, m, _⟩ := h x
    have b := (contractible_basis (⟨x, m⟩ : u)).map Subtype.val
    rw [o.isOpenEmbedding_subtypeVal.map_nhds_eq] at b
    rw [hasBasis_self]
    intro t ht
    obtain ⟨i, p, hi⟩ := b.mem_iff.mp ht
    exact ⟨_, b.mem_of_mem p, (IsEmbedding.subtypeVal.homeomorphImage i)
      |>.contractibleSpace_iff.mp p.2, hi⟩

theorem slc_charts (E : Type*) (M : Type*) [TopologicalSpace E] [TopologicalSpace M]
    [ChartedSpace E M] [StronglyLocallyContractibleSpace E] :
    StronglyLocallyContractibleSpace M := by
  apply slc_local
  intro x
  let e := chartAt E x
  have := e.open_target.stronglyLocallyContractibleSpace
  exact ⟨_, e.open_source, mem_chart_source E x,
    e.toHomeomorphSourceTarget.isOpenEmbedding.stronglyLocallyContractibleSpace⟩

theorem slc_normed (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    StronglyLocallyContractibleSpace E :=
  .of_bases (fun _ => Metric.nhds_basis_ball) fun x r h =>
    (convex_ball x r).contractibleSpace ⟨x, Metric.mem_ball_self h⟩

theorem slc_sphere {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : Nonempty (X ≃ₜ sphereEucl n)) : StronglyLocallyContractibleSpace X := by
  have := slc_normed (EuclideanSpace ℝ (Fin n))
  have := slc_charts (EuclideanSpace ℝ (Fin n)) (sphereEucl n)
  exact h.some.isOpenEmbedding.stronglyLocallyContractibleSpace

end Yamabe.Continuation.RationalCohomology

end

end OAI
