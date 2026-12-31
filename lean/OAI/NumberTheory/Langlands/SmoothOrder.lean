module

public import OAI.NumberTheory.Langlands.HilbRep.SemiTopology
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Finite-order decomposition

A continuous linear map on smooth vectors, into any Banach space,
is a finite sum of continuous linear maps on the Hilbert space
precomposed with elements of the enveloping algebra. This follows
from the initial topology, and extension by orthogonal projection
in finite products. We also prove it uniformly for pointwise bounded
families via Banach-Steinhaus.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {V H E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Factor through a Hilbert space, with a norm bound. -/
lemma exists_clm_factor (T : V →ₗ[ℂ] E) (j : V →ₗ[ℂ] H)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ v, ‖T v‖ ≤ C * ‖j v‖) :
    ∃ L : H →L[ℂ] E, ‖L‖ ≤ C ∧ ∀ v, T v = L (j v) := by
  let S := j.range.topologicalClosure
  let i := j.codRestrict S fun v => j.range.le_topologicalClosure ⟨v, rfl⟩
  have hd : DenseRange i := by
    intro x
    rw [closure_subtype]
    have he : Subtype.val '' Set.range i = Set.range j := by rw [← Set.range_comp]; rfl
    rw [he]
    exact x.property
  have : CompleteSpace S := j.range.isClosed_topologicalClosure.completeSpace_coe
  refine ⟨(T.extendOfNorm i).comp S.orthogonalProjectionOnto, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
    exact (LinearMap.norm_extendOfNorm_apply_le hd C h _).trans
      (mul_le_mul_of_nonneg_left (S.norm_orthogonalProjectionOnto_apply_le x) hC)
  · intro v
    change T v = T.extendOfNorm i (S.orthogonalProjectionOnto (i v))
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact (LinearMap.extendOfNorm_eq hd ⟨C, h⟩ v).symm

/-- Factor through a finite family of coordinates. -/
lemma exists_clm_factor_sum {ι : Type*} (T : V →ₗ[ℂ] E) (j : ι → V →ₗ[ℂ] H) (s : Finset ι)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, ‖T v‖ ≤ C * (s.sup (fun i => (normSeminorm ℂ H).comp (j i))) v) :
    ∃ L : ι → H →L[ℂ] E, (∀ i, ‖L i‖ ≤ C) ∧ ∀ v, T v = ∑ i ∈ s, L i (j i v) := by
  classical
  let P := PiLp 2 (fun _ : s => H)
  let e : V →ₗ[ℂ] P := (WithLp.linearEquiv 2 ℂ (s → H)).symm.toLinearMap.comp
    (LinearMap.pi (fun i : s => j i))
  have hle : s.sup (fun i => (normSeminorm ℂ H).comp (j i)) ≤
      (normSeminorm ℂ P).comp e :=
    Finset.sup_le fun i hi v => PiLp.norm_apply_le (e v) ⟨i, hi⟩
  obtain ⟨A, hA, he⟩ := exists_clm_factor T e hC fun v =>
    (h v).trans (mul_le_mul_of_nonneg_left (hle v) hC)
  let k (i : s) : H →ₗᵢ[ℂ] P :=
    { (WithLp.linearEquiv 2 ℂ (s → H)).symm.toLinearMap.comp
        (LinearMap.single ℂ (fun _ : s => H) i) with
      norm_map' := fun x => PiLp.norm_single 2 (fun _ => H) i x }
  have ee (v) : e v = ∑ i : s, k i (j i v) := by
    apply (WithLp.linearEquiv 2 ℂ (s → H)).injective
    rw [map_sum]
    change (fun i : s => j i v) = ∑ i : s, Pi.single i (j i v)
    ext t
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun i => if hi : i ∈ s then A.comp (k ⟨i, hi⟩).toContinuousLinearMap else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · rename_i hi
      refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
      change ‖A (k ⟨i, hi⟩ x)‖ ≤ _
      simpa only [LinearIsometry.norm_map] using A.le_of_opNorm_le hA (k ⟨i, hi⟩ x)
    · rwa [norm_zero]
  · intro v
    rw [he, ee, map_sum, ← Finset.sum_attach s]
    refine Finset.sum_congr ?_ fun i _ => ?_
    · simp
    · dsimp only
      rw [dite_eq_left i.property]
      rfl

namespace HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] (π : HilbRep G)

/-- Finite order decomposition, uniform family. -/
lemma exists_uniform_eq_sum_dρs {ι : Type*} (T : ι → π.Smooth →L[ℂ] E)
    (hb : ∀ v, BddAbove (Set.range fun i => ‖T i v‖)) :
    ∃ (s : Finset (List (LieAlg G))) (C : ℝ) (A : ι → List (LieAlg G) → π →L[ℂ] E),
      0 < C ∧ (∀ i xs, ‖A i xs‖ ≤ C) ∧
      ∀ i v, T i v = ∑ xs ∈ s, A i xs (π.dρs xs v) := by
  let p i := (normSeminorm ℂ E).comp (T i).toLinearMap
  have hp : BddAbove (Set.range p) := Seminorm.bddAbove_range_iff.mpr hb
  have hc : Continuous ⇑(⨆ i, p i) := by
    rw [Seminorm.coe_iSup_eq hp]
    exact Seminorm.continuous_iSup p (fun i => (T i).continuous.norm) hp
  obtain ⟨s, C, hC, h⟩ :=
    Seminorm.bound_of_continuous π.withSeminorms_jetSemi (⨆ i, p i) hc
  choose A hA hT using fun i => exists_clm_factor_sum (T i).toLinearMap
    (fun xs => (π.sVal.comp (π.dρs xs)).toLinearMap) s C.coe_nonneg
    (fun v => (le_ciSup hp i v).trans (h v))
  exact ⟨s, C, A, NNReal.coe_pos.mpr (pos_of_ne_zero hC), hA, hT⟩

/-- Finite order decomposition. -/
lemma exists_eq_sum_dρs (T : π.Smooth →L[ℂ] E) :
    ∃ (s : Finset (List (LieAlg G))) (A : List (LieAlg G) → π →L[ℂ] E),
      ∀ v, T v = ∑ xs ∈ s, A xs (π.dρs xs v) := by
  obtain ⟨s, _, A, _, _, h⟩ := π.exists_uniform_eq_sum_dρs (fun _ : Unit => T)
    (fun _ => (Set.finite_range _).bddAbove)
  exact ⟨s, A (), h ()⟩

end HilbRep

end OAI.NumberTheory.Langlands
