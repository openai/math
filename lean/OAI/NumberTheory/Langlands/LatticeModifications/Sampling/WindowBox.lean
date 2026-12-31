module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Generates

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps

/-! Compact preimages on coordinate slices. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands

open Affinoid Berk Set

variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fintype ι]

local notation "P" => TateAlg ι K

private theorem compactParam {T : Type} [TopologicalSpace T] [CompactSpace T]
    (X : ι → C(T,K)) (h : ∀ i t, ‖X i t‖ ≤ 1) :
    ∃ p : T → P →ₐ[K] K, Continuous p ∧ ∀ t i, p t (TateAlg.X i) = X i t := by
  have hx i : PowerBounded (X i) :=
    .of_norm_le_one (((X i).norm_le zero_le_one).mpr (h i))
  let e := TateAlg.eval K X hx
  exact ⟨fun t => (ContinuousMap.evalAlgHom K K t).comp e,
    continuous_pts_iff.mpr (fun a => (e a).continuous),
    fun t i => congrArg (fun f : C(T,K) => f t) (TateAlg.eval_X _ _ _ _)⟩

theorem compact_coords (D : ι → Set K) (hc : ∀ i, IsCompact (D i))
    (hn : ∀ i, ∀ t ∈ D i, ‖t‖ ≤ 1) :
    IsCompact {x : P →ₐ[K] K | ∀ i, x (TateAlg.X i) ∈ D i} := by
  have hTc (i) := isCompact_iff_compactSpace.mp (hc i)
  let T := (i : ι) → D i
  obtain ⟨p,ct,hp⟩ := compactParam (K := K) (T := T) (ι := ι)
    (fun i => ⟨(fun t => (t i).val),by fun_prop⟩)
    (fun i t => hn i _ (t i).property)
  convert isCompact_range ct using 1
  ext x
  refine ⟨fun h => ⟨(fun i => ⟨_,h i⟩),?_⟩,?_⟩
  · exact tate_ext (by simp) (fun i => hp _ i)
  · rintro ⟨t,rfl⟩ i
    rw [hp]
    exact (t i).property

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
