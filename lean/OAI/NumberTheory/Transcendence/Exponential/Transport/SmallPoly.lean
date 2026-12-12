module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-!
# Rounding complex polynomials with algebraic-integer coefficients

A coarse size for the peak symbols (EP transport proof). No bound on the
degree of the *number field* is needed. In fact even if the coefficients
to be approximated are arbitrary complex numbers, they can be approximated
arbitrarily accurately while keeping a house bound almost unchanged.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Transport

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial Real

variable {ι : Type*}

/-- Small degree and small house of each coefficient. -/
structure SmallPoly (r : ℝ) (p : MvPolynomial ι qbar) : Prop where
  degree : p.totalDegree ≤ r
  integral (d) : IsIntegral ℤ (coeff d p)
  house (σ : qbar →+* ℂ) (d) : ‖σ (coeff d p)‖ ≤ exp r

namespace SmallPoly

lemma degree_le_of_support_subset {R S : Type*} [CommSemiring R] [CommSemiring S]
    {p : MvPolynomial ι R} {q : MvPolynomial ι S} (h : p.support ⊆ q.support) :
    p.totalDegree ≤ q.totalDegree :=
  totalDegree_le_iff.mpr fun d hd => (totalDegree_le_iff.mp (le_refl q.totalDegree)) d (h hd)

lemma totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    (p : MvPolynomial ι R) (f : R →+* S) :
    (p.map f).totalDegree ≤ p.totalDegree :=
  degree_le_of_support_subset (support_map_subset ..)

variable {s r : ℝ} {p : MvPolynomial ι qbar}

lemma mono (h : SmallPoly s p) (hs : s ≤ r) : SmallPoly r p where
  degree := h.degree.trans hs
  integral := h.integral
  house σ d := (h.house σ d).trans (exp_le_exp.mpr hs)

lemma nonneg (h : SmallPoly r p) : 0 ≤ r := (Nat.cast_nonneg _).trans h.degree

lemma zero (hr : 0 ≤ r) : SmallPoly r (0 : MvPolynomial ι qbar) where
  degree := by simpa
  integral _ := by simp [isIntegral_zero]
  house _ _ := by simp [exp_nonneg]

lemma card_support [Fintype ι] {R : Type*} [CommSemiring R] {q : MvPolynomial ι R}
    (h : q.totalDegree ≤ r) : q.support.card ≤ exp (Fintype.card ι * r) := by
  rw [exp_nat_mul]
  refine le_trans (b := ((q.totalDegree : ℝ) + 1) ^ Fintype.card ι) ?_ ?_
  · exact_mod_cast q.card_support_le
  · exact pow_le_pow_left₀ (by positivity) ((add_le_add_left h 1).trans (add_one_le_exp _)) _

lemma norm_map_le [Fintype ι] (h : SmallPoly r p) (σ : qbar →+* ℂ) :
    ‖p.map σ‖ ≤ exp ((Fintype.card ι + 1 : ℝ) * r) := by
  rw [add_mul, one_mul, exp_add, MvPolynomial.norm_eq_sum]
  have hd : (p.map σ).totalDegree ≤ r :=
    (Nat.cast_le.mpr (totalDegree_map_le ..)).trans h.degree
  refine (Finset.sum_le_card_nsmul _ _ (exp r) ?_).trans ?_
  · intro i _
    rw [coeff_map_apply]
    apply h.house
  · rw [nsmul_eq_mul]
    gcongr
    exact card_support hd

lemma conjugate (h : SmallPoly r p) (τ : qbar →+* qbar) : SmallPoly r (p.map τ) where
  degree := (Nat.cast_le.mpr (totalDegree_map_le ..)).trans h.degree
  integral d := by
    rw [coeff_map_apply]
    exact (h.integral d).map_of_comp_eq (RingHom.id _) τ (Subsingleton.elim _ _)
  house σ d := by rw [coeff_map_apply]; exact h.house (σ.comp τ) d

/-! ### Archimedean approximation -/

private lemma round_ge_one (x : ℝ) (hx : 1 ≤ x) (ε : ℝ) (he : 0 < ε) :
    ∃ z : qbar, ‖(z : ℂ) - x‖ ≤ ε ∧ IsIntegral ℤ z ∧
      ∀ σ : qbar →+* ℂ, ‖σ z‖ ≤ x + ε := by
  have xp : 0 < x := by linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 : ℝ) (y := (x+ε)/x)
    ((one_lt_div xp).mpr (by linarith))
  have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
  rw [div_pow, lt_div_iff₀ (by positivity)] at hm
  let n := ⌈x ^ m⌉₊
  let y : ℝ := (n : ℝ) ^ (m : ℝ)⁻¹
  have hy : y ^ m = n := Real.rpow_inv_natCast_pow (by positivity) hm0
  have yn : 0 ≤ y := by unfold y; positivity
  have xy : x ≤ y := le_of_pow_le_pow_left₀ hm0 yn (by rw [hy]; exact Nat.le_ceil _)
  have hy' : y ≤ x + ε := by
    apply le_of_pow_le_pow_left₀ hm0 (by positivity)
    rw [hy]
    linarith [one_le_pow₀ (n := m) hx, Nat.ceil_lt_add_one (show 0 ≤ x^m by positivity)]
  have hcy : (y : ℂ) ^ m = n := by exact_mod_cast hy
  have hyInt : IsIntegral ℤ (y : ℂ) := IsIntegral.of_pow (Nat.pos_of_ne_zero hm0)
    (hcy.symm ▸ isIntegral_natCast n)
  let z : qbar := ⟨y, mem_algebraicClosure_iff.mpr hyInt.tower_top.isAlgebraic⟩

  have hz : z ^ m = n := by
    apply Subtype.ext; simpa [z] using hcy
  refine ⟨z, ?_, IsIntegral.of_pow (Nat.pos_of_ne_zero hm0) ?_, fun σ ↦ ?_⟩
  · change ‖(y : ℂ) - x‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · rw [hz]
    exact isIntegral_natCast _
  · refine le_trans ?_ hy'
    apply le_of_pow_le_pow_left₀ hm0 yn
    rw [← norm_pow, ← map_pow, hz, hy, map_natCast, Complex.norm_natCast]

private lemma round_real (x : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ z : qbar, ‖(z : ℂ) - x‖ ≤ ε ∧ IsIntegral ℤ z ∧
      ∀ σ : qbar →+* ℂ, ‖σ z‖ ≤ |x| + 2 + ε := by
  obtain ⟨z,hz,hi,hσ⟩ := round_ge_one (|x|+1) (by linarith [abs_nonneg x]) ε he
  cases le_total 0 x with
  | inl hx =>
    refine ⟨z-1, ?_, hi.sub isIntegral_one, fun σ ↦ ?_⟩
    · rw [abs_of_nonneg hx, Complex.ofReal_add, Complex.ofReal_one, add_comm, ← sub_sub] at hz
      simpa using hz
    · rw [map_sub, map_one]
      linarith [norm_sub_le (σ z) 1, norm_one (α := ℂ), hσ σ]
  | inr hx =>
    refine ⟨1-z, ?_, isIntegral_one.sub hi, fun σ ↦ ?_⟩
    · rw [abs_of_nonpos hx, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one] at hz
      push_cast
      rw [← norm_neg]
      ring_nf at hz ⊢
      exact hz
    · rw [map_sub, map_one]
      linarith [norm_sub_le 1 (σ z), norm_one (α := ℂ), hσ σ]

/-- Approximation by an algebraic integer, with house at most a
constant factor larger (using an additive constant near zero). -/
lemma round_complex (x : ℂ) (ε : ℝ) (he : 0 < ε) :
    ∃ z : qbar, ‖(z : ℂ) - x‖ ≤ ε ∧ IsIntegral ℤ z ∧
      ∀ σ : qbar →+* ℂ, ‖σ z‖ ≤ 2 * ‖x‖ + 4 + ε := by
  obtain ⟨a,ha,ia,hσa⟩ := round_real x.re (ε/2) (by linarith)
  obtain ⟨b,hb,ib,hσb⟩ := round_real x.im (ε/2) (by linarith)
  have hI : IsIntegral ℤ Complex.I := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [Complex.I_sq]; exact isIntegral_one.neg)
  let i : qbar := ⟨Complex.I, mem_algebraicClosure_iff.mpr hI.tower_top.isAlgebraic⟩
  have hi : i ^ 2 = -1 := by apply Subtype.ext; simp [i]
  refine ⟨a+b*i, ?_, ia.add (ib.mul ?_), fun σ ↦ ?_⟩
  · push_cast
    have e : (a : ℂ) + (b : ℂ) * (i : ℂ) - x = (a-x.re) + (b-x.im) * Complex.I := by
      change _ + _ * Complex.I - x = _
      linear_combination Complex.re_add_im x
    rw [e]
    apply le_trans (norm_add_le ..)
    rw [norm_mul, Complex.norm_I]
    linarith
  · exact IsIntegral.of_pow (by decide : 0 < 2) (hi.symm ▸ isIntegral_one.neg)
  · have hi' : ‖σ i‖ = 1 := by
      apply pow_left_inj₀ (n := 2) (by positivity) (by positivity) (by decide) |>.mp
      rw [← norm_pow, ← map_pow, hi]
      simp
    rw [map_add,map_mul]
    apply le_trans (norm_add_le ..)
    rw [norm_mul, hi']
    linarith [hσa σ, hσb σ, Complex.abs_re_le_norm x, Complex.abs_im_le_norm x]

lemma round (r : ℝ) (hr : 0 ≤ r) (f : MvPolynomial ι ℂ)
    (hd : f.totalDegree ≤ r) (hn : ‖f‖ ≤ exp r) {ε : ℝ} (he : 0 < ε) :
    ∃ g : MvPolynomial ι qbar, SmallPoly (r+7) g ∧
      g.support ⊆ f.support ∧ ‖g.map (algebraMap qbar ℂ) - f‖ ≤ ε := by
  classical
  obtain ⟨δ,hδ,hδ₁,hδε⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (f.support.card : ℝ) * δ ≤ ε := by
    refine ⟨min 1 (ε/(f.support.card+1 : ℝ)), by positivity, min_le_left .., ?_⟩
    have := (le_div_iff₀' (by positivity : 0 < (f.support.card+1 : ℝ))).mp
      (min_le_right 1 (ε/(f.support.card+1 : ℝ)))
    linarith [show 0 < min 1 (ε/(f.support.card+1 : ℝ)) by positivity]
  choose z hz hi hσ using fun d => round_complex (coeff d f) δ hδ
  let g := ∑ d ∈ f.support, monomial d (z d)
  have cg (d) : coeff d g = if d ∈ f.support then z d else 0 := by
    simp [g, coeff_sum, coeff_monomial]
  have hs : g.support ⊆ f.support := by
    intro d hd
    rw [mem_support_iff] at hd
    change coeff d g ≠ 0 at hd
    rw [cg] at hd
    by_contra ht
    exact hd (ite_eq_right ht)
  refine ⟨g, ⟨?_, fun d ↦ ?_, fun σ d ↦ ?_⟩, hs, ?_⟩
  · exact (Nat.cast_le.mpr (degree_le_of_support_subset hs)).trans (hd.trans (by linarith))
  · rw [cg]
    split
    · exact hi _
    · exact isIntegral_zero
  · rw [cg]
    split
    · apply le_trans (hσ d σ)
      rw [exp_add]
      calc
        _ ≤ exp r * (7+1) := by
          linarith [norm_coeff_le d f, one_le_exp hr]
        _ ≤ _ := by gcongr; exact add_one_le_exp _
    · simp [exp_nonneg]
  · rw [norm_eq_sum_of_support_subset (s := f.support)]
    · refine le_trans (Finset.sum_le_card_nsmul _ _ δ fun d hd => ?_) (by simpa only [nsmul_eq_mul])
      rw [coeff_sub_apply, coeff_map_apply, cg, ite_eq_left hd]
      exact hz _
    · exact (support_sub ..).trans (Finset.union_subset ((support_map_subset _ _).trans hs) (by rfl))

lemma round_eval (r : ℝ) (hr : 0 ≤ r) (f : MvPolynomial ι ℂ)
    (hd : f.totalDegree ≤ r) (hn : ‖f‖ ≤ exp r) {B ε : ℝ} (hB : 1 ≤ B) (he : 0 < ε) :
    ∃ g : MvPolynomial ι qbar, SmallPoly (r+7) g ∧
      ∀ x : ι → ℂ, (∀ i, ‖x i‖ ≤ B) →
        ‖eval x (g.map (algebraMap qbar ℂ)) - eval x f‖ ≤ ε := by
  obtain ⟨g,hg,hs,he⟩ := round r hr f hd hn (show 0 < ε / (B^f.totalDegree) by positivity)
  refine ⟨g,hg, fun x hx => ?_⟩
  rw [← map_sub]
  apply le_trans (norm_eval_le_pow hB hx _)
  apply le_trans _ ((le_div_iff₀ (by positivity : 0 < B ^ f.totalDegree)).mp he)
  gcongr
  exact (totalDegree_sub ..).trans
    (max_le ((totalDegree_map_le ..).trans (degree_le_of_support_subset hs)) le_rfl)

end SmallPoly
end OAI.NumberTheory.Transcendence.Exponential.Transport
