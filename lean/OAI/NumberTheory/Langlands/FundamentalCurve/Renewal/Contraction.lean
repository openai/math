module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Optimizing against a matrix contraction

Basic lemma used both for the upper bound and for its saturation (fc:ht:bessel
and fc:ht:quaternion). Only finite lists and square matrices are needed, not
general Hilbert–Schmidt operators.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open scoped InnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A contractive real matrix. -/
def Contractive (a : ι → ι → ℝ) : Prop :=
  ∀ t : ι → ℝ, ∑ i, (∑ j, a i j * t j)^2 ≤ ∑ j, (t j)^2

/-- Matrix-weighted sum of scalar products of two lists. -/
def correlate (a : ι → ι → ℝ) (v w : ι → E) : ℝ :=
  ∑ i, ∑ j, a i j * ⟪w i, v j⟫_ℝ

variable {a : ι → ι → ℝ}

/-- Construct a matrix contraction from a bilinear estimate attached to an orthonormal
list; we test on linear combinations. -/
theorem Contractive.of_form {e : ι → E} (he : Orthonormal ℝ e)
    (h : ∀ s t : ι → ℝ,
      (∑ i, ∑ j, s i * t j * a i j)^2 ≤
        ‖∑ i, s i • e i‖^2 * ‖∑ j, t j • e j‖^2) :
    Contractive a := by
  have norm_sq (s : ι → ℝ) : ‖∑ i, s i • e i‖^2 = ∑ i, (s i)^2 := by
    simpa [real_inner_self_eq_norm_sq, sq] using he.inner_sum s s Finset.univ
  intro t
  let s (i : ι) := ∑ j, a i j * t j
  change ∑ i, (s i)^2 ≤ _
  have mul (i : ι) : (∑ j, s i * t j * a i j) = (s i)^2 := by
    rw [sq, show s i * s i = s i * ∑ j, a i j * t j from rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  specialize h s t
  simp only [mul, norm_sq] at h
  by_cases hpos : 0 < ∑ i, (s i)^2
  · apply le_of_mul_le_mul_left _ hpos
    rwa [← sq]
  · exact (le_of_not_gt hpos).trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem norm_sum_sq_le_aux [FiniteDimensional ℝ E]
    (ha : Contractive a) (v : ι → E) :
    ∑ i, ‖∑ j, a i j • v j‖^2 ≤ ∑ j, ‖v j‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  have norm_sq (x : E) : ‖x‖^2 = ∑ k, (⟪b k, x⟫_ℝ)^2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm x, sq]
  simp_rw [norm_sq, inner_sum, real_inner_smul_right]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => ha (fun j => ⟪b k, v j⟫_ℝ)

theorem Contractive.norm_sum_sq_le (ha : Contractive a) (v : ι → E) :
    ∑ i, ‖∑ j, a i j • v j‖^2 ≤ ∑ j, ‖v j‖^2 := by
  let S := Submodule.span ℝ (Set.range v)
  let v' : ι → S := fun j => ⟨_, Submodule.subset_span (Set.mem_range_self j)⟩
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  simpa only [← Submodule.norm_coe, v', Submodule.coe_sum, SetLike.val_smul, Subtype.coe_mk] using
    norm_sum_sq_le_aux ha v'

theorem correlate_eq (a : ι → ι → ℝ) (v w : ι → E) :
    correlate a v w = ∑ i, ⟪w i, ∑ j, a i j • v j⟫_ℝ := by
  simp only [correlate, inner_sum, real_inner_smul_right]

theorem Contractive.correlate_defect (ha : Contractive a) (v w : ι → E) :
    (∑ i, (‖v i‖^2 - ‖w i‖^2 + ‖w i - ∑ j, a i j • v j‖^2)) ≤
      2 * ((∑ i, ‖v i‖^2) - correlate a v w) := by
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, correlate_eq]
  linarith [ha.norm_sum_sq_le v]

omit [InnerProductSpace ℝ E] in
private theorem term_nonneg (x y z : E) (h : ‖y‖ ≤ ‖x‖) :
    0 ≤ ‖x‖^2 - ‖y‖^2 + ‖y - z‖^2 :=
  add_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h _)) (sq_nonneg _)

theorem Contractive.correlate_le (ha : Contractive a)
    (v w : ι → E) (h : ∀ i, ‖w i‖ ≤ ‖v i‖) :
    correlate a v w ≤ ∑ i, ‖v i‖^2 := by
  have h0 := (ha.correlate_defect v w).trans' (Finset.sum_nonneg fun i _ =>
    term_nonneg _ _ _ (h i))
  linarith

omit [InnerProductSpace ℝ E] in
private theorem term_eq (x y z : E) (h : ‖y‖ ≤ ‖x‖)
    (h' : ‖x‖^2 - ‖y‖^2 + ‖y - z‖^2 = 0) :
    y = z ∧ ‖y‖ = ‖x‖ := by
  have he : ‖y‖ = ‖x‖ := by
    nlinarith [norm_nonneg y]
  rw [he, sub_self, zero_add] at h'
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h')), he⟩

/-- Equality case in the correlation estimate. -/
theorem Contractive.of_eq_correlate (ha : Contractive a)
    (v w : ι → E) (h : ∀ i, ‖w i‖ ≤ ‖v i‖)
    (h' : correlate a v w = ∑ i, ‖v i‖^2) (i : ι) :
    w i = ∑ j, a i j • v j ∧ ‖w i‖ = ‖v i‖ := by
  refine term_eq _ _ _ (h i) (le_antisymm ?_ (term_nonneg _ _ _ (h i)))
  have ht := ha.correlate_defect v w
  rw [h', sub_self, mul_zero] at ht
  exact ht.trans' (Finset.single_le_sum
    (fun j _ => term_nonneg _ _ (∑ k, a j k • v k) (h j)) (Finset.mem_univ i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
