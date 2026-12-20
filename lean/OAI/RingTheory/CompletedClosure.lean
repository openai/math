module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Algebra.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion

/-!
# Algebraic extension norms and completed algebraic closures

A complete ultrametric field has a unique extension of its norm to an
algebraic extension. This norm is the spectral norm, including when the
base field is trivially valued. Finite extensions are again complete.

`exists_dense_isAlgClosed` constructs a complete algebraically closed
extension in which the elements algebraic over the original field are dense.
The argument approximates roots to arbitrary accuracy, so it also applies
to inseparable polynomials.

`mem_closure_of_isSeparable` treats relative algebraic closure in a
complete, nontrivially normed field. The completion of a relatively
algebraically closed subfield is relatively separably closed.
-/

@[expose] public section

namespace OAI.RingTheory.CompletedClosure
noncomputable section

open UniformSpace

universe u

section Extension

/-- Every normed field extension of a nonarchimedean field is nonarchimedean. -/
theorem isUltrametricDist (K L : Type*) [NormedField K] [IsUltrametricDist K]
    [NormedField L] [NormedAlgebra K L] : IsUltrametricDist L := by
  rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
  intro n
  rw [← map_natCast (algebraMap K L), norm_algebraMap']
  exact IsUltrametricDist.norm_natCast_le_one K n

variable {K L M : Type*} [NormedField K] [IsUltrametricDist K]

section Trivial

/-- Spectral norm of an algebraic element for a trivially normed base. -/
theorem spectralNorm_eq_one [Field L] [Algebra K L] (h : ∀ a : K, ‖a‖ ≤ 1)
    {x : L} (hx : IsAlgebraic K x) (hx0 : x ≠ 0) : spectralNorm K L x = 1 := by
  have H {y : L} (hy : IsAlgebraic K y) : spectralNorm K L y ≤ 1 :=
    (spectralValue_le_one_iff (minpoly.monic hy.isIntegral)).2 fun _ => h _
  refine le_antisymm (H hx) ?_
  calc
    1 = spectralNorm K L (x * x⁻¹) := by rw [mul_inv_cancel₀ hx0, spectralNorm_one]
    _ ≤ spectralNorm K L x * spectralNorm K L x⁻¹ := spectralNorm_mul hx hx.inv
    _ ≤ spectralNorm K L x := mul_le_of_le_one_right (spectralNorm_nonneg _) (H hx.inv)

/-- Norm of a nonzero algebraic element for a trivially normed base. -/
theorem norm_eq_one [NormedField L] [NormedAlgebra K L] (h : ∀ a : K, ‖a‖ ≤ 1)
    {x : L} (hx : IsAlgebraic K x) (hx0 : x ≠ 0) : ‖x‖ = 1 := by
  have := isUltrametricDist K L
  have H {y : L} (hy : IsAlgebraic K y) (hy0 : y ≠ 0) : ‖y‖ ≤ 1 := by
    rw [← spectralNorm_eq_one h hy hy0]
    exact norm_le_spectralNorm
      (f := (NormedAlgebra.toMulAlgebraNorm K L).toAlgebraNorm)
      (MulRingNorm.isPowMul (NormedAlgebra.toMulAlgebraNorm K L).toMulRingNorm)
      (IsUltrametricDist.isNonarchimedean_norm (R := L)) hy
  refine le_antisymm (H hx hx0) ?_
  calc
    1 = ‖x‖ * ‖x⁻¹‖ := by rw [← norm_mul, mul_inv_cancel₀ hx0, norm_one]
    _ ≤ ‖x‖ := mul_le_of_le_one_right (norm_nonneg _) (H hx.inv (inv_ne_zero hx0))

end Trivial

variable [CompleteSpace K]

section Existence

variable [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- Multiplicativity of spectral norm, including trivially valued base. -/
theorem spectralNorm_mul_eq (x y : L) :
    spectralNorm K L (x * y) = spectralNorm K L x * spectralNorm K L y := by
  by_cases h : ∃ a : K, 1 < ‖a‖
  · let : NontriviallyNormedField K := ⟨h⟩
    exact spectralAlgNorm_mul (K := K) x y
  · push Not at h
    have H {z : L} (hz : z ≠ 0) : spectralNorm K L z = 1 :=
      spectralNorm_eq_one h (Algebra.IsAlgebraic.isAlgebraic _) hz
    obtain rfl | hx := eq_or_ne x 0
    · rw [zero_mul, spectralNorm_zero, zero_mul]
    obtain rfl | hy := eq_or_ne y 0
    · rw [mul_zero, spectralNorm_zero, mul_zero]
    rw [H (mul_ne_zero hx hy), H hx, H hy, one_mul]

variable (K L)

/-- Extending the norm of the complete base field along an algebraic extension. -/
@[implicit_reducible]
def normedField : NormedField L :=
  let N : MulRingNorm L := { spectralAlgNorm K L with
    map_one' := spectralNorm_one (K := K)
    map_mul' := spectralNorm_mul_eq (K := K) }
  (MulRingNorm.mulRingNormEquivAbsoluteValue N).toNormedField

/-- Compatibility of `CompletedClosure.normedField` with the base. -/
@[implicit_reducible]
def normedAlgebra :
    letI := normedField K L
    NormedAlgebra K L :=
  letI := normedField K L
  ⟨fun a x => by
    rw [Algebra.smul_def, norm_mul]
    change spectralNorm K L (algebraMap K L a) * ‖x‖ ≤ ‖a‖ * ‖x‖
    rw [spectralNorm_extends]⟩

end Existence

section Uniqueness

variable [NormedField L] [NormedField M] [NormedAlgebra K L] [NormedAlgebra K M]

open IntermediateField in
/-- On any algebraic element, the norm coincides with spectral norm. -/
theorem norm_eq_spectralNorm {x : L} (hx : IsAlgebraic K x) :
    ‖x‖ = spectralNorm K L x := by
  by_cases h : ∃ a : K, 1 < ‖a‖
  · let : NontriviallyNormedField K := ⟨h⟩
    have := adjoin.finiteDimensional hx.isIntegral
    exact (NormedAlgebra.norm_eq_spectralNorm K (AdjoinSimple.gen K x)).trans
      (spectralNorm.eq_of_tower (L := L) _)
  · push Not at h
    obtain rfl | hx0 := eq_or_ne x 0
    · rw [norm_zero, spectralNorm_zero]
    rw [norm_eq_one h hx hx0, spectralNorm_eq_one h hx hx0]

/-- Norms agree for elements with the same nonzero minimal polynomial. -/
theorem norm_eq_of_minpoly_eq {x : L} {y : M} (hx : IsAlgebraic K x)
    (h : minpoly K x = minpoly K y) : ‖x‖ = ‖y‖ := by
  have hy : IsAlgebraic K y := by
    apply IsIntegral.isAlgebraic
    rw [← minpoly.ne_zero_iff, ← h, minpoly.ne_zero_iff]
    exact hx.isIntegral
  rw [norm_eq_spectralNorm hx, norm_eq_spectralNorm hy, spectralNorm, spectralNorm, h]

/-- An algebra map preserves the norm of any algebraic element. -/
theorem norm_map (f : L →ₐ[K] M) {x : L} (hx : IsAlgebraic K x) : ‖f x‖ = ‖x‖ :=
  (norm_eq_of_minpoly_eq hx (minpoly.algHom_eq f f.injective x).symm).symm

/-- An algebra map out of an algebraic extension is an isometry. -/
theorem isometry [Algebra.IsAlgebraic K L] (f : L →ₐ[K] M) : Isometry f :=
  AddMonoidHomClass.isometry_of_norm f fun x =>
    norm_map f (Algebra.IsAlgebraic.isAlgebraic x)

end Uniqueness

variable (K L)

/-- A finite extension of a complete nonarchimedean field is complete. -/
theorem completeSpace_of_finiteDimensional [NormedField L] [NormedAlgebra K L] [FiniteDimensional K L] :
    CompleteSpace L := by
  by_cases h : ∃ a : K, 1 < ‖a‖
  · let : NontriviallyNormedField K := ⟨h⟩
    exact FiniteDimensional.complete K L
  · push Not at h
    have : DiscreteUniformity L := by
      rw [discreteUniformity_iff_setRelId_mem_uniformity, Metric.mem_uniformity_dist]
      refine ⟨1, zero_lt_one, ?_⟩
      intro x y hxy
      change x = y
      by_contra hne
      rw [dist_eq_norm_sub, norm_eq_one h (Algebra.IsAlgebraic.isAlgebraic _)
        (sub_ne_zero.mpr hne)] at hxy
      exact lt_irrefl _ hxy
    infer_instance

end Extension

section Approximation

variable {k K Ω : Type*} [Field k] [NormedField K] [Algebra k K]

open Polynomial in
/-- If `k` is dense in `K`, then in an algebraically closed field `Ω/K`, every
`K`-algebraic element is in the closure of the `k`-algebraic elements. -/
theorem mem_closure_of_isAlgebraic [NormedField Ω] [NormedAlgebra K Ω] [IsAlgClosed Ω]
    [Algebra k Ω] [IsScalarTower k K Ω]
    (hd : DenseRange (algebraMap k K)) {x : Ω} (hx : IsAlgebraic K x) :
    x ∈ closure {y : Ω | IsAlgebraic k y} := by
  -- Approximate the minimal polynomial, then use continuity of roots.
  rw [Metric.mem_closure_iff]
  intro ε hε
  let f : K[X] := minpoly K x
  have hf : f.Monic := minpoly.monic hx.isIntegral
  have hdg : 0 < f.natDegree := minpoly.natDegree_pos hx.isIntegral
  let M := max ‖x‖ 1
  have hM : 0 < M := by unfold M; positivity
  have hδ : 0 < (ε / M) ^ f.natDegree / ((f.natDegree : ℝ) + 1) := by positivity
  obtain ⟨g, hg, hdeg, hc⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hf hδ
  have hdeg' : (g.map (algebraMap k K)).natDegree = f.natDegree := by
    rw [natDegree_map, hdeg]
  obtain ⟨y, hy, hxy⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hδ
    (show aeval x f = 0 from minpoly.aeval K x) hf (hg.map _) hdeg' hc (IsAlgClosed.splits _)
  have hy' := (mem_aroots'.1 hy).2
  rw [aeval_map_algebraMap] at hy'
  refine ⟨y, show IsAlgebraic k y from ⟨g, hg.ne_zero, hy'⟩, ?_⟩
  rw [dist_eq_norm_sub]
  refine hxy.trans_eq ?_
  rw [mul_div_cancel₀ _ (by positivity),
      Real.pow_rpow_inv_natCast (by positivity) hdg.ne']
  exact div_mul_cancel₀ _ hM.ne'

open IntermediateField in
/-- The completion of an algebraically closed nonarchimedean field stays algebraically
closed, including in positive characteristic. -/
theorem isAlgClosed_of_dense [IsAlgClosed k] [IsUltrametricDist K] [CompleteSpace K]
    (hd : DenseRange (algebraMap k K)) : IsAlgClosed K := by
  let Ω := AlgebraicClosure K
  let := normedField K Ω
  let := normedAlgebra K Ω
  -- `K` is closed in `Ω`, so approximation of algebraic elements gives `Ω = K`.
  have hclosed : IsClosed (Set.range (algebraMap K Ω)) :=
    (AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' Ω)).isClosedEmbedding.isClosed_range
  have hsurj : Function.Surjective (algebraMap K Ω) := by
    intro x
    refine closure_minimal ?_ hclosed
      (mem_closure_of_isAlgebraic hd (Algebra.IsAlgebraic.isAlgebraic x))
    intro y hy
    change IsAlgebraic k y at hy
    have := adjoin.finiteDimensional hy.isIntegral
    have hbot : y ∈ (⊥ : IntermediateField k Ω) := adjoin_simple_eq_bot_iff.mp
      (eq_bot_of_isAlgClosed_of_isAlgebraic _)
    obtain ⟨a, rfl⟩ := mem_bot.mp hbot
    exact ⟨_, (IsScalarTower.algebraMap_apply k K Ω a).symm⟩
  exact IsAlgClosed.of_ringEquiv Ω K
    (RingEquiv.ofBijective _ ⟨(algebraMap K Ω).injective, hsurj⟩).symm

end Approximation

private theorem exists_dense_complete (K : Type u)
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (_ : NormedAlgebra K Ω),
      Dense {x : Ω | IsAlgebraic K x} := by
  let L := AlgebraicClosure K
  let := normedField K L
  let := normedAlgebra K L
  have := isUltrametricDist K (Completion L)
  have hd : DenseRange (algebraMap L (Completion L)) := Completion.denseRange_coe
  refine ⟨Completion L, inferInstance, inferInstance, inferInstance,
    isAlgClosed_of_dense hd, inferInstance, Dense.mono ?_ hd⟩
  rintro _ ⟨x, rfl⟩
  exact IsAlgebraic.algHom (IsScalarTower.toAlgHom K L (Completion L))
    (Algebra.IsAlgebraic.isAlgebraic x)

/-- A completed algebraic closure as existential data. -/
theorem exists_dense_isAlgClosed (K : Type u) [NormedField K] [IsUltrametricDist K] :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (_ : NormedAlgebra K Ω),
      Dense {x : Ω | IsAlgebraic K x} := by
  have := isUltrametricDist K (Completion K)
  obtain ⟨Ω, _, _, _, _, _, hd⟩ := exists_dense_complete (Completion K)
  let := NormedAlgebra.restrictScalars K (Completion K) Ω
  have : IsScalarTower K (Completion K) Ω := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro x
  refine closure_minimal ?_ isClosed_closure (hd x)
  exact fun _ hy => mem_closure_of_isAlgebraic (K := Completion K) Completion.denseRange_coe hy

end

/-! ## Relative algebraic closure and completion

The inverse function theorem allows us to perturb one polynomial coefficient
at a time while retaining a simple root.
-/

noncomputable section
open Polynomial Set Filter Topology

private theorem simple_root_mem {M : Type*} [NontriviallyNormedField M] [CompleteSpace M]
    (K : Subfield M) (hK : ∀ y : M, IsAlgebraic K y → y ∈ K)
    (s : Finset ℕ) (f : M[X]) (hf : ∀ i, f.coeff i ∈ K.topologicalClosure)
    (hs : ∀ i ∉ s, f.coeff i ∈ K) (x : M) (hx : f.eval x = 0)
    (hd : (derivative f).eval x ≠ 0) :
    x ∈ K.topologicalClosure := by
  induction s using Finset.induction_on generalizing f x with
  | empty =>
    obtain ⟨g, he⟩ : f ∈ lifts (algebraMap K M) :=
      (lifts_iff_coeff_lifts f).mpr fun i => ⟨⟨_, hs i (by simp)⟩, rfl⟩
    change g.map (algebraMap K M) = f at he
    refine K.le_topologicalClosure (hK x ⟨g, ?_, ?_⟩)
    · rintro rfl; exact hd (by simp [← he])
    · rw [← eval_map_algebraMap, he]; exact hx
  | @insert i s _ ih =>
    by_contra hn
    have h0 : x ≠ 0 := fun he => hn (he ▸ zero_mem _)
    -- c(y) is the coefficient at i that would make y a root.
    let v y := f.eval y / y ^ i
    let c y := f.coeff i - v y
    let g y := f - C (v y) * X ^ i
    have dv := (f.hasStrictDerivAt x).div (hasStrictDerivAt_pow i x) (pow_ne_zero _ h0)
    have hv : v x = 0 := by simp [v, hx]
    have ev : ∀ᶠ y in 𝓝 x, (derivative (g y)).eval y ≠ 0 := by
      have cont (p : M[X]) := (p.hasStrictDerivAt x).hasDerivAt.continuousAt
      have cv : ContinuousAt v x := dv.hasDerivAt.continuousAt
      have cd : ContinuousAt (fun y => (derivative (g y)).eval y) x := by
        simp only [g, map_sub, derivative_C_mul, eval_sub, eval_mul, eval_C]
        exact (cont _).sub (cv.mul (cont _))
      exact cd.eventually_ne (by simpa [g, hv])
    have im := Filter.image_mem_map (m := c)
      (inter_mem (K.isClosed_topologicalClosure.isOpen_compl.mem_nhds hn) ev)
    have hmap : Filter.map c (𝓝 x) = 𝓝 (c x) :=
      (dv.const_sub _).map_nhds_eq (by simp [hx, hd, pow_ne_zero _ h0])
    rw [hmap, show c x = f.coeff i by simp [c, hv]] at im
    -- Pick y sufficiently near x, with c(y) in K.
    obtain ⟨_, ⟨y, ⟨hy, hdy⟩, rfl⟩, hc⟩ :=
      (mem_closure_iff_nhds (s := (K : Set M))).mp (hf i) _ im
    change y ∉ K.topologicalClosure at hy
    refine hy (ih (g y) ?_ ?_ y ?_ hdy)
    · intro j
      dsimp [g]
      rw [coeff_sub, coeff_C_mul_X_pow]
      split
      · subst j; exact K.le_topologicalClosure hc
      · rw [sub_zero]; exact hf j
    · intro j hj
      dsimp [g]
      rw [coeff_sub, coeff_C_mul_X_pow]
      split
      · subst j; exact hc
      · rw [sub_zero]
        exact hs j (by simpa [hj])
    · have h0y : y ≠ 0 := fun he => hy (he ▸ zero_mem _)
      simp [g, v, pow_ne_zero _ h0y]

/-- Every element separable over the completion of a relatively algebraically
closed subfield already belongs to that completion. -/
theorem mem_closure_of_isSeparable {M : Type*} [NormedField M] [CompleteSpace M]
    (hnt : ∃ x : M, 1 < ‖x‖) (K : Subfield M)
    (hK : ∀ y : M, IsAlgebraic K y → y ∈ K)
    (x : M) (hx : IsSeparable K.topologicalClosure x) :
    x ∈ K.topologicalClosure := by
  let : NontriviallyNormedField M := .mk hnt
  let f := (minpoly K.topologicalClosure x).map (algebraMap _ M)
  refine simple_root_mem K hK f.support f ?_ ?_ x ?_ ?_
  · intro i
    simp only [f, coeff_map]
    exact Subtype.property _
  · intro i hi
    rw [show f.coeff i = 0 by simpa [mem_support_iff] using hi]
    exact K.zero_mem
  · exact (eval_map_algebraMap ..).trans (minpoly.aeval ..)
  · simp only [f, derivative_map, eval_map_algebraMap]
    exact Polynomial.Separable.aeval_derivative_ne_zero hx (minpoly.aeval ..)

end
end OAI.RingTheory.CompletedClosure
