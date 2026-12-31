module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Optimize

/-!
# Four coefficients

Elementary lemmas for the optimization in Paper 2. We have a
complex bilinear form `p` on row space, norm ≤1 with respect to
a vector-valued map `v`. Four families of real coefficients are
available: real and minus imaginary parts of the Gram entries,
and real and imaginary parts of the `p` entries. We apply equality
in the optimization to determine arbitrary coefficients from a
finite list.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {d : Type}
variable {ι : Type} [Fintype ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (v : (d → ℂ) →ₗ[ℂ] V) (p : (d → ℂ) → (d → ℂ) → ℂ)

/-- Complex bilinear and bounded. -/
structure Elastic : Prop where
  bilin : ∃ B : (d → ℂ) →ₗ[ℂ] (d → ℂ) →ₗ[ℂ] ℂ, ∀ x y, p x y = B x y
  bound : ∀ x y, ‖p x y‖ ≤ ‖v x‖ * ‖v y‖

/-- The four coefficients. -/
def coeff (x y : d → ℂ) : Q4 → ℝ
  | .one => (⟪v y, v x⟫_ℂ).re
  | .i => -(⟪v y, v x⟫_ℂ).im
  | .j => (p x y).re
  | .k => (p x y).im

def coeffs (x : ι → d → ℂ) (q : Q4) (i j : ι) := coeff v p (x i) (x j) q

theorem sum_coeff (s : SkewOp E) (x y : d → ℂ) (a b : E) :
    ∑ q, coeff v p x y q * ⟪s.L q a, b⟫_ℝ =
      (⟪v y, v x⟫_ℂ * star ⟪b, a⟫_ℂ + p x y * star (s.omega a b)).re := by
  rw [show star ⟪b, a⟫_ℂ = ⟪a, b⟫_ℂ by simp]
  simp [-inner_conj_symm, Q4.sum, coeff, real_inner_eq_re_inner ℂ, s.omega_apply, inner_smul_left]
  ring

theorem four_coeffs (s : SkewOp E) (x : ι → d → ℂ) (a : ι → E) :
    four s (coeffs v p x) a =
      ∑ i, ∑ j, (⟪v (x j), v (x i)⟫_ℂ * star ⟪a j, a i⟫_ℂ +
        p (x i) (x j) * star (s.omega (a i) (a j))).re := by
  simp only [four, correlate, Function.comp_apply, coeffs, ← sum_coeff]
  rw [Finset.sum_comm]; congr; funext; rw [Finset.sum_comm]

variable {v p}

namespace Elastic

theorem coeff_le (h : Elastic v p) (x y) (q : Q4) :
    |coeff v p x y q| ≤ ‖v x‖ * ‖v y‖ := by
  have he : ‖⟪v y, v x⟫_ℂ‖ ≤ _ := (norm_inner_le_norm ..).trans_eq (mul_comm ..)
  cases q
  · exact (Complex.abs_re_le_norm _).trans he
  · rw [coeff, abs_neg]; exact (Complex.abs_im_le_norm _).trans he
  · exact (Complex.abs_re_le_norm _).trans (h.bound x y)
  · exact (Complex.abs_im_le_norm _).trans (h.bound x y)

theorem contractive (h : Elastic v p) (x : ι → d → ℂ)
    (he : Orthonormal ℝ (v ∘ x)) (q : Q4) :
    Contractive (coeffs v p x q) := by
  apply Contractive.of_form he
  intro a b
  simp only [Function.comp_apply, ← Complex.coe_smul, ← map_smul, ← map_sum, ← mul_pow]
  let y (a : ι → ℝ) := ∑ i, (a i : ℂ) • x i
  have e : coeff v p (y a) (y b) q = ∑ i, ∑ j, a i * b j * coeffs v p x q i j := by
    obtain ⟨B,hB⟩ := h.bilin
    cases q <;>
      simp only [coeffs, coeff, hB, y, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, inner_sum] <;>
      simp [-Complex.coe_smul, sum_inner, inner_smul_left, inner_smul_right, Finset.mul_sum,
        mul_assoc, mul_left_comm, Finset.sum_neg_distrib] <;>
      rw [Finset.sum_comm]
  rw [← e]
  exact sq_le_sq' (abs_le.mp (h.coeff_le ..)).1 (abs_le.mp (h.coeff_le ..)).2

private theorem tilt (a b c : ℝ) (h : ∀ t : ℝ, (1+t*a)^2 ≤ 1+2*t*b+t^2*c) :
    a = b := by
  let d := 1 + |c|
  have hd : 0 < d := by unfold d; positivity
  let t := (a-b)/d
  have he : 2*t*(a-b) ≤ t^2*d := by
    have : c ≤ d := (le_abs_self c).trans (le_add_of_nonneg_left (by norm_num))
    linarith [h t, sq_nonneg (t*a), mul_le_mul_of_nonneg_left this (sq_nonneg t)]
  rw [show a-b = t*d from (div_mul_cancel₀ _ hd.ne').symm] at he
  have hzero : t^2*d = 0 := le_antisymm (by linarith) (by positivity)
  have ht : t = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_right hd.ne')
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right hd.ne')

theorem tight (h : Elastic v p) (x y) (hx : ‖v x‖ = 1) (hy : ‖v y‖ = 1)
    (he : (p x y).re = 1) (z) :
    p x z = ⟪v y, v z⟫_ℂ := by
  obtain ⟨B,hB⟩ := h.bilin
  rw [hB] at he ⊢
  have hr (z) : (B x z).re = ⟪v y, v z⟫_ℝ := by
    apply tilt _ _ (‖v z‖ ^ 2)
    intro t
    have hl := sq_le_sq.mpr (show |(p x (y + (t : ℂ) • z)).re| ≤ |‖v x‖ * _| from
      (h.coeff_le _ _ .j).trans (le_abs_self _))
    rw [hx, one_mul, hB, map_add, map_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul, he, map_add, map_smul, Complex.coe_smul,
      norm_add_sq_real, hy, real_inner_smul_right, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs] at hl
    linarith
  refine Complex.ext (hr z) ?_
  simpa [real_inner_eq_re_inner ℂ, inner_smul_right] using hr (Complex.I • z)

theorem eq_left (h : Elastic v p) {x y} (e : v x = v y) (z) : p x z = p y z := by
  obtain ⟨B,hB⟩ := h.bilin
  rw [hB, hB]
  simpa [e, hB, sub_eq_zero] using h.bound (x-y) z

/-- Equality determination of the skew coefficients. -/
theorem matchesSkew (h : Elastic v p) (s : SkewOp E) (j : V →ₗᵢ[ℂ] E)
    (e : ι → V) (he : Orthonormal ℝ e) (x : ι → d → ℂ) (hx : ∀ i, v (x i) = e i)
    (ha : ∀ i, s.J (j (e i)) = ∑ k, coeffs v p x .j i k • j (e k) ∧
      ‖s.J (j (e i))‖ = ‖j (e i)‖)
    (z y) (hz : v z ∈ Submodule.span ℝ (Set.range e)) :
    p z y = s.omega (j (v z)) (j (v y)) := by
  obtain ⟨B,hB⟩ := h.bilin
  have base (i) : p (x i) y = s.omega (j (e i)) (j (v y)) := by
    let c (k) := (p (x i) (x k)).re
    let u := ∑ k, (c k : ℂ) • x k
    have eu : v u = ∑ k, c k • e k := by
      simp [u, hx, ← Complex.coe_smul]
    have hu : s.J (j (e i)) = j (v u) := by
      rw [(ha i).1, eu]
      simp only [map_sum, ← Complex.coe_smul, map_smul]
      rfl
    have hn : ‖v u‖ = 1 := by
      rw [← j.norm_map, ← hu, (ha i).2, j.norm_map, he.norm_eq_one]
    rw [s.omega_apply, hu, j.inner_map_map]
    refine h.tight (x i) u (by rw [hx, he.norm_eq_one]) hn ?_ y
    have ho : ⟪v u, v u⟫_ℝ = 1 := by simp [hn]
    rw [← ho, eu, he.inner_sum, hB]
    simp [u, -Complex.coe_smul, hB, c]
  obtain ⟨a,haz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  let u := ∑ k, (a k : ℂ) • x k
  have hu : v z = v u := by rw [← haz]; simp [u, hx, ← Complex.coe_smul]
  rw [h.eq_left hu, hB, ← haz]
  simp [u, ← hB, base, ← Complex.coe_smul]

variable {X : Type*} [TopologicalSpace X] [Fintype d]

theorem continuous (h : Elastic v p) {a b : X → d → ℂ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => p (a x) (b x)) := by
  obtain ⟨B,hB⟩ := h.bilin
  simp_rw [hB]
  let L := LinearMap.toContinuousLinearMap.toLinearMap.comp B
  exact (L.continuous_of_finiteDimensional.comp ha).clm_apply hb

theorem continuous_four (h : Elastic v p) (s : SkewOp E)
    {a : X → ι → d → ℂ} {b : X → ι → E}
    (ha : ∀ i, Continuous (a · i)) (hb : ∀ i, Continuous (b · i)) :
    Continuous (fun x => four s (coeffs v p (a x)) (b x)) := by
  simp_rw [four_coeffs]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    Complex.continuous_re.comp
      ((((v.continuous_of_finiteDimensional.comp (ha j)).inner
        (v.continuous_of_finiteDimensional.comp (ha i))).mul ((hb j).inner (hb i)).star).add
        ((h.continuous (ha i) (ha j)).mul
          ((s.omega.continuous.comp (hb i)).clm_apply (hb j)).star))

end Elastic
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
