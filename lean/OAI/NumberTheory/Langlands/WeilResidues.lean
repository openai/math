module

public import OAI.NumberTheory.Langlands.Oscillation
public import OAI.NumberTheory.Langlands.HadamardAPI
import OAI.NumberTheory.Langlands.MerUnits.HadamardLine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Taking residues via Hadamard expansion and Fourier inversion
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open Complex MeasureTheory Set
open scoped Real

namespace Inverts

variable {f g : ℝ → ℂ} {σ z : ℂ}

/-- Pairing with a pole on a vertical line to either side, by Fubini. -/
private lemma expIntegral (h : Inverts (fun x ↦ exp (σ*x) * f x) g)
    {S : Set ℝ} (hi : IntegrableOn (fun x : ℝ ↦ exp ((z-σ)*x)) S) :
    HasIntegralValue volume
      (fun t : ℝ ↦ (∫ x : ℝ in S, exp ((z-(σ+I*t))*x)) * g t)
      (2 * π * ∫ x : ℝ in S, exp (z*x) * f x) := by
  let p (t x : ℝ) := exp ((z-(σ+I*t))*x) * g t
  have hp : Integrable (Function.uncurry p) (volume.prod (volume.restrict S)) := by
    have : Continuous (Function.uncurry p) := by
      unfold Function.uncurry p; have := h.continuous; fun_prop
    refine (h.zero.1.mul_prod hi).mono this.aestronglyMeasurable ?_
    apply ae_of_all
    rintro ⟨t, x⟩
    dsimp [p]
    simp only [norm_mul, norm_exp]
    simpa using le_of_eq (mul_comm _ _)
  simp_rw [← integral_mul_const]
  refine ⟨hp.integral_prod_left, ?_⟩
  rw [integral_integral_swap hp, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [p, show ∀ t : ℝ, (z-(σ+I*t))*x = (z-σ)*x + -I*t*x by intros; ring]
  simp_rw [exp_add, mul_assoc (exp _), integral_const_mul]
  rw [(h.inv x).2, mul_left_comm, ← mul_assoc (exp _), ← exp_add]
  ring_nf

lemma pole_right (h : Inverts (fun x ↦ exp (σ*x) * f x) g) (hz : z.re < σ.re) :
    HasIntegralValue volume (fun t : ℝ ↦ (σ+I*t-z)⁻¹ * g t)
      (2 * π * ∫ x : ℝ in Ioi 0, exp (z*x) * f x) := by
  refine (h.expIntegral (z := z)
    (integrableOn_exp_mul_complex_Ioi (by simpa) 0)).congr (fun t ↦ ?_) rfl
  rw [integral_exp_mul_complex_Ioi (by simpa), ← neg_sub (σ+I*t) z, div_neg]
  simp [neg_div]

lemma pole_left (h : Inverts (fun x ↦ exp (σ*x) * f x) g) (hz : σ.re < z.re) :
    HasIntegralValue volume (fun t : ℝ ↦ (σ+I*t-z)⁻¹ * g t)
      (-(2 * π * ∫ x : ℝ in Iic 0, exp (z*x) * f x)) := by
  refine ((h.expIntegral (z := z) (integrableOn_exp_mul_complex_Iic (by simpa) 0)).const_mul
    (-1)).congr (fun t ↦ ?_) (by ring)
  rw [integral_exp_mul_complex_Iic (by simpa), ← neg_sub (σ+I*t) z, div_neg]
  simp

private lemma sub_const (h : Inverts (fun x ↦ exp (σ*x) * f x) g)
    {k : ℝ → ℂ} {u : ℂ} (hk : HasIntegralValue volume (fun t ↦ k t * g t) u)
    (v : ℂ) : (∫ t, (k t - v) * g t) = u - v * (2 * π * f 0) := by
  simp_rw [sub_mul]
  simpa using (hk.sub (h.zero.const_mul v)).2

/-- The regularization constants in the pole pairings cancel between the two
lines. The resulting sum of half-line integrals is a Laplace transform. -/
lemma pole_reg_sub {τ : ℂ} {G : ℝ → ℂ}
    (h : Inverts (fun x ↦ exp (σ*x) * f x) g)
    (H : Inverts (fun x ↦ exp (τ*x) * f x) G)
    (hz : z.re < σ.re) (hZ : τ.re < z.re) (hi : LaplaceIntegrable f z) (v : ℂ) :
    (∫ t : ℝ, ((σ+I*t-z)⁻¹ - v) * g t) -
      (∫ t : ℝ, ((τ+I*t-z)⁻¹ - v) * G t) =
      2 * π * laplace f z := by
  rw [h.sub_const (h.pole_right hz), H.sub_const (H.pole_left hZ), sub_sub_sub_cancel_right,
    sub_neg_eq_add, ← mul_add, ← compl_Ioi]
  exact congrArg _ (integral_add_compl measurableSet_Ioi hi)

end Inverts

namespace MerUnits.QuotOrderOne

/-- Test a meromorphic function of quotient order one against Laplace transforms
on two vertical lines, with the divisor in a smaller strip.

One can think of this as integrating the logarithmic derivative around the
rectangle and taking residues. We avoid horizontals altogether by expanding
into partial fractions on the two verticals. -/
lemma residue_sum [Hadamard] {L : MerUnits} (hq : L.QuotOrderOne)
    {f g G : ℝ → ℂ} {σ τ u v : ℂ} (c : ℂ)
    (hs : ∀ z, L.ord z ≠ 0 → (z-c).re ∈ Icc (τ.re+1) (σ.re-1))
    (hi : ∀ z, L.ord z ≠ 0 → LaplaceIntegrable f (z-c))
    (h : Inverts (fun x ↦ exp (σ*x) * f x) g)
    (H : Inverts (fun x ↦ exp (τ*x) * f x) G)
    (hd : ∃ C > 0, ∀ t, ‖g t‖ ≤ C * (1 + |t|)^(-(2 : ℝ)))
    (hD : ∃ C > 0, ∀ t, ‖G t‖ ≤ C * (1 + |t|)^(-(2 : ℝ)))
    (hr : HasIntegralValue volume
      (fun t : ℝ ↦ logDeriv L (c+(σ+I*t)) * g t) (2 * π * u))
    (hl : HasIntegralValue volume
      (fun t : ℝ ↦ logDeriv L (c+(τ+I*t)) * G t) (2 * π * v)) :
    HasSum (fun z ↦ L.ord z * laplace f (z-c)) (u-v) := by
  have ha : ∀ z, L.ord z ≠ 0 → 1 ≤ |(c+σ).re - z.re| := by
    intro z hz
    have := (hs z hz).2
    apply (le_abs_self _).trans'
    rw [sub_re] at this
    rw [add_re]
    linarith
  have hb : ∀ z, L.ord z ≠ 0 → 1 ≤ |(c+τ).re - z.re| := by
    intro z hz
    have := (hs z hz).1
    apply (neg_le_abs _).trans'
    rw [sub_re] at this
    rw [add_re]
    linarith
  have hw : ∀ z, L.ord z ≠ 0 → 1 ≤ ‖c+σ-z‖ :=
    fun z hz ↦ (ha z hz).trans (abs_re_le_norm (c+σ-z))
  have he := (hq.hasSum_integral_logDeriv_sub ha hw h.continuous hd).sub
    (hq.hasSum_integral_logDeriv_sub hb hw H.continuous hD)
  simp only [add_assoc] at he
  rw [h.sub_const hr, H.sub_const hl, sub_sub_sub_cancel_right, ← mul_sub] at he
  have hn : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2*π : ℝ) ≠ 0)
  rw [← inv_mul_cancel_left₀ hn (u-v)]
  refine (he.mul_left _).congr_fun (fun z ↦ ?_)
  rw [← mul_sub]
  by_cases hz : L.ord z = 0
  · simp [hz]
  obtain ⟨hz₁, hz₂⟩ := hs z hz
  simp_rw [show ∀ t, c+t-z = t-(z-c) by intros; ring]
  rw [h.pole_reg_sub H (by linarith) (by linarith) (hi z hz)]
  field_simp

end MerUnits.QuotOrderOne
end OAI.NumberTheory.Langlands
