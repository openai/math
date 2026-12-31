module

public import OAI.NumberTheory.Langlands.ProjectiveTensorConvergence
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Slice expansion

Projective tensor with Hilbert second factor: contractions against continuous linear functionals
on the second factor determine the tensor. In fact we give a (not necessarily absolute)
summable expansion using any Hilbert basis.
-/

noncomputable section
public section

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

namespace OAI.NumberTheory.Langlands.PTensor

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [T0Space E]

section

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Contraction against a functional on the second factor. -/
def slice (f : F →L[𝕜] 𝕜) : E ⊗π[𝕜] F →L[𝕜] E :=
  lift (((lsmul 𝕜 𝕜).comp f).flip)

@[simp] lemma slice_tmul (f : F →L[𝕜] 𝕜) (x : E) (y : F) :
    slice f (x ⊗πₜ[𝕜] y) = f y • x := by
  simp [slice]

end

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {ι : Type*} (b : HilbertBasis ι 𝕜 F)

private def partialSum (s : Finset ι) : F →L[𝕜] F :=
  ∑ i ∈ s, (innerSL 𝕜 (b i)).smulRight (b i)

private lemma partialSum_apply (s : Finset ι) (x : F) :
    partialSum b s x = ∑ i ∈ s, ⟪b i, x⟫_𝕜 • b i := by
  simp [partialSum]

private lemma norm_partialSum (s : Finset ι) : ‖partialSum b s‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  set y := partialSum b s x
  have h (i) (hi : i ∈ s) : ⟪b i, y⟫_𝕜 = ⟪b i, x⟫_𝕜 := by
    rw [show y = _ from partialSum_apply b s x]
    exact b.orthonormal.inner_right_sum (fun i => ⟪b i, x⟫_𝕜) hi
  have h' : ⟪y, y⟫_𝕜 = ⟪y, x⟫_𝕜 := by
    conv => lhs; lhs; rw [show y = _ from partialSum_apply b s x]
    conv => rhs; lhs; rw [show y = _ from partialSum_apply b s x]
    rw [sum_inner, sum_inner]
    exact Finset.sum_congr rfl fun i hi => by rw [inner_smul_left, h i hi, inner_smul_left]
  rcases (norm_nonneg y).eq_or_lt with hy | hy
  · exact hy.symm.trans_le (norm_nonneg _)
  · apply le_of_mul_le_mul_left _ hy
    rw [← pow_two, ← inner_self_eq_norm_sq (𝕜 := 𝕜), h']
    exact re_inner_le_norm _ _

lemma hasSum_slice (t : E ⊗π[𝕜] F) :
    HasSum (fun i => slice (innerSL 𝕜 (b i)) t ⊗πₜ[𝕜] b i) t := by
  let I : E →L[𝕜] E := .id _ _
  have h (s : Finset ι) : ∑ i ∈ s, slice (innerSL 𝕜 (b i)) t ⊗πₜ[𝕜] b i =
      map I (partialSum b s) t := by
    induction t with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | tmul x y => simp [I, partialSum_apply]
    | add u v hu hv => simp [Finset.sum_add_distrib, hu, hv]
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, _) atTop (𝓝 t)
  have hsum : Tendsto (fun s => map I (partialSum b s) t) atTop
      (𝓝 (map I (ContinuousLinearMap.id 𝕜 F) t)) := by
    refine tendsto_map (fun _ => tendsto_const_nhds) (fun y => ?_) ⟨‖I‖, by simp⟩
      ⟨1, .of_forall (norm_partialSum b)⟩ t
    simp only [id_apply, partialSum_apply]
    change HasSum (fun i => ⟪b i, y⟫_𝕜 • b i) y
    simpa only [HilbertBasis.repr_apply_apply] using b.hasSum_repr y
  simpa only [h, I, map_id, id_apply] using hsum

lemma slice_ext [CompleteSpace F] {s t : E ⊗π[𝕜] F}
    (h : ∀ y, slice (innerSL 𝕜 y) s = slice (innerSL 𝕜 y) t) : s = t := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis 𝕜 F
  have hs := hasSum_slice b s
  simp_rw [h] at hs
  exact hs.unique (hasSum_slice b t)

end OAI.NumberTheory.Langlands.PTensor
