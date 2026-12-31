module

public import OAI.NumberTheory.Langlands.Tensor.TowerAPI
public import OAI.NumberTheory.Langlands.Tensor.CalibrationAPI

import OAI.NumberTheory.Langlands.Tensor.ComparisonCompact
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Adelic comparison in inner product spaces (P9 input from P1)

Direct compactness passage from finite-dimensional subspaces.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor

open Filter Price Topology

namespace AdelicLimit

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private abbrev E (i : Finset X) : Submodule ℝ X :=
  Submodule.span ℝ (i : Set X)

local instance (i : Finset X) : FiniteDimensional ℝ (E i) :=
  FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)

private def proj (i : Finset X) : X →L[ℝ] (E i) :=
  (E i).orthogonalProjectionOnto

private theorem proj_eq (x : X) :
    ∀ᶠ i in atTop, (proj i x).val = x := by
  classical
  filter_upwards [eventually_ge_atTop ({x} : Finset X)] with i hi
  exact congrArg (fun y : E i => y.val)
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨x, Submodule.subset_span (hi (Finset.mem_singleton_self x))⟩)

variable {K : Type} [Field K] {u : Ultrafilter (Finset X)}

private theorem get (hu : (u : Filter (Finset X)) ≤ atTop) {τ : Tariff K}
    {p : ∀ i : Finset X, Price (E i) K} (hp : ∀ i, (p i).MetricLaw τ) :
    ∃ q : Price X K, q.MetricLaw τ ∧ Tendsto (fun i => (p i).along (proj i)) u (𝓝 q) := by
  obtain ⟨q,hq,h⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_law_gap_le τ (dist (α := X))) (u.map (fun i => (p i).along (proj i)))
    (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter (Finset X)), _ from Eventually.of_forall fun i => by
      refine ⟨(hp i).toLaw.along (proj i), fun x y => ?_⟩
      rw [along_gap, (hp i).gap_eq, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (E i).norm_orthogonalProjectionOnto_apply_le _))
  change Tendsto (fun i => (p i).along (proj i)) u (𝓝 q) at h
  refine ⟨q, ⟨hq.1, fun x y => ?_⟩, h⟩
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_gap h hq.1.toWeakLaw x y)
    tendsto_const_nhds (hu ?_)
  filter_upwards [proj_eq x, proj_eq y] with i hx hy
  rw [along_gap, (hp i).gap_eq]
  exact congrArg₂ dist hx hy

private theorem homogeneous {p : ∀ i : Finset X, Price (E i) K}
    (hp : ∀ i, (p i).Homogeneous)
    {q : Price X K} (h : Tendsto (fun i => (p i).along (proj i)) u (𝓝 q)) :
    q.Homogeneous := by
  intro t ht
  refine tendsto_nhds_unique_of_eventuallyEq (((continuous_along _).tendsto _).comp h)
    (((continuous_scale ht.le).tendsto _).comp h) (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply, along_along]
  rw [show (proj i) ∘ (t • ·) = (t • ·) ∘ (proj i) from
        funext fun x => (proj i).map_smul t x, ← along_along, hp i t ht]
  refine Price.ext fun A v => ?_
  rw [along_eval, scale_eval, scale_eval, along_eval]

private theorem single [NumberField K] (hu : (u : Filter (Finset X)) ≤ atTop)
    {p : ∀ i : Finset X, Price (E i) K}
    (hp : ∀ i, (p i).SingleWitness .all)
    {q : Price X K} (hq : q.MetricLaw .trivial)
    (h : Tendsto (fun i => (p i).along (proj i)) u (𝓝 q)) :
    q.SingleWitness .all := by
  classical
  intro J _ v hv hall c hc τ α _ A t ht
  choose Q hQ e using fun i => hp i v hv hall c hc (A.map (proj i)) t ht
  choose z hz lim using (fun j : J => get hu (fun i => (hQ i j).toMetricLaw))
  refine ⟨z, fun j => ⟨hz j, DominatedBy.limit (lim j) h
    (Eventually.of_forall fun i => (hQ i j).toDominatedBy.along (proj i)), ?_⟩, ?_⟩
  · intro a s
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_width (lim j) (hz j).toWeakLaw s) (tendsto_width h hq.toWeakLaw s)
      (Eventually.of_forall fun i => by
        simp only [along_width]
        exact (hQ i j).width_infinite a _)
  · refine le_of_tendsto' (x := (u : Filter (Finset X))) (tendsto_finsetSum Finset.univ ?_) e
    intro j _
    have aux {ν : Tariff K} {P : ∀ i : Finset X, Price (E i) K} {b : Price X K}
        (hb : b.MetricLaw ν) (l : Tendsto (fun i => (P i).along (proj i)) u (𝓝 b)) :
        Tendsto (fun i => ((P i).eval (A.map (proj i)) t).unbotD 0)
          u (𝓝 ((b.eval A t).unbotD 0)) :=
      (continuousAt_unbotD 0 (hb.bot_iff.not.mpr ht)).tendsto.comp
        (by simpa only [along_eval] using tendsto_eval l A t)
    exact tendsto_const_nhds.mul
      ((((aux hq h).add tendsto_const_nhds).sub (aux (hz j) (lim j))).div_const _)

public theorem basic [SingleWitnessAPI] (h : EuclideanBasic) : BasicAdelic X .all := by
  intro K _ _ _
  choose p hp hg ha using (fun i : Finset X => h (E i) K)
  obtain ⟨q,hq,l⟩ := get (Ultrafilter.of_le _) hp
  exact ⟨q,hq,homogeneous hg l,hq.singleWitness_iff.mp
    (single (Ultrafilter.of_le _) (fun i => (hp i).singleWitness_iff.mpr (ha i)) hq l)⟩

end AdelicLimit

public theorem innerProductAdelic_of_basic [TowerAPI] [SingleWitnessAPI]
    (h : EuclideanBasic) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Adelic X .all ∅ :=
  (AdelicLimit.basic h).adelic

end OAI.NumberTheory.Langlands.Tensor
