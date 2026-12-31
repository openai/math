module

public import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A saving in long recurrences

Pure number-field argument. The mid entries are algebraic integers `x,y`
of house bounded by the growth rate at the mid point times the start budget.
After a long wait (`2^n` shifts) they have become
`a^(2^n) • (x, y + c*2^n*x)`, where `c=0` (plain) or `c=1` (Jordan). Suppose
`a` is not integral, grows faster than allowed, or grows at full speed
with `c=1`. Then these entries could not still be integral and within
budget **unless** `x` had house much smaller than allowed. In fact we get
a saving of size enough to force a putative starting entry to vanish.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Filter NumberField

variable {E : Type} [Field E] [NumberField E]

def start (n : ℕ) : ℝ := (3 / 2) ^ n
def mid (R : ℝ) (D n : ℕ) : ℝ := start n * R ^ (D*n)
def far (R : ℝ) (D n : ℕ) : ℝ := mid R D n * R ^ (2^n : ℕ)

def ShortOf (r : ℝ) (x : 𝓞 E) : Prop := house (x : E) ≤ r

def Saved (R : ℝ) (D n : ℕ) (a : E) (c : ℕ) : Prop :=
  ∃ r, 0 ≤ r ∧ r ≤ mid R D n ∧
    (∀ x y x' y' : 𝓞 E, ShortOf (mid R D n) x → ShortOf (mid R D n) y →
      ShortOf (far R D n) x' → ShortOf (far R D n) y' →
      (x' : E) = a ^ (2^n : ℕ) * x →
      (y' : E) = a ^ (2^n : ℕ) * (y + ((2^n * c : ℕ) : E) * x) →
      ShortOf r x) ∧
    ∀ z : 𝓞 E, house (a ^ (D*n) * (z : E)) ≤ r → z = 0

theorem ShortOf.mono {x : 𝓞 E} {r s} (h : ShortOf r x) (le : r ≤ s) :
    ShortOf s x := le_trans h le

namespace Saved

variable {R : ℝ} {D n : ℕ} {a : E} {c : ℕ}

private theorem peak (z : E) : ∃ σ : E →+* ℂ, house z = ‖σ z‖ := by
  obtain ⟨σ,-,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun τ : E →+* ℂ ↦ nnnorm (τ z))
  exact ⟨σ, by rw [house_eq_sup', h]; rfl⟩

private theorem scale (h : ∀ σ : E →+* ℂ, ‖σ a‖ = R) (k : ℕ) (z : E) :
    house (a ^ k * z) = R ^ k * house z := by
  obtain ⟨σ,hσ⟩ := peak (a ^ k * z)
  have r : 0 ≤ R := (h σ) ▸ norm_nonneg _
  obtain ⟨τ,hτ⟩ := peak z
  apply le_antisymm
  · rw [hσ,map_mul,map_pow,norm_mul,norm_pow,h]
    exact mul_le_mul_of_nonneg_left (norm_embedding_le_house ..) (pow_nonneg r _)
  · rw [hτ, ← h τ, ← norm_pow, ← norm_mul, ← map_pow, ← map_mul]
    exact norm_embedding_le_house ..

private theorem house_gap (z : 𝓞 E) (lt : house (z : E) < 1) : z = 0 := by
  by_contra nz
  exact lt.not_ge (one_le_house_of_isIntegral z.property (by simpa))

private theorem diff (x y : E) : house (x - y) ≤ house x + house y := by
  rw [house, map_sub]
  exact norm_sub_le ..

end Saved

theorem overtake {a b : ℝ} (ha : 0 < a) (h : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * a ^ n < b ^ n := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha).mpr h)).eventually
    (eventually_gt_atTop C)] with n hn
  rwa [← lt_div_iff₀ (pow_pos ha _), ← div_pow]

namespace Saved

variable {R : ℝ} {D n : ℕ} {a : E} {c : ℕ}

theorem jordan (hR : 0 < R) (h : ∀ σ : E →+* ℂ, ‖σ a‖ = R) (D) :
    ∀ᶠ n in atTop, Saved R D n a 1 := by
  filter_upwards [overtake (a := 3/2) (b := 2) (by norm_num) (by norm_num) 4] with n big
  refine ⟨R^(D*n) / 2, by positivity,
    (half_le_self (by positivity)).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num))), ?_, ?_⟩
  · intro x y x' y' _ hy _ hy' _ eq
    rw [ShortOf, eq, mul_one, scale h, far, mul_comm (mid ..)] at hy'
    have sum := le_of_mul_le_mul_left hy' (pow_pos hR _)
    have bd := (diff _ _).trans (add_le_add sum hy)
    rw [add_sub_cancel_left, house_nat_mul, Nat.cast_pow, Nat.cast_ofNat, mid, start] at bd
    unfold ShortOf
    refine le_of_mul_le_mul_left (bd.trans ?_) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right big.le (pow_pos hR (D*n)).le]
  · intro z hz
    rw [scale h, div_eq_mul_one_div] at hz
    exact house_gap z ((le_of_mul_le_mul_left hz (by positivity)).trans_lt (by norm_num))

private theorem vanish (hR : 0 < R) (ne : a ≠ 0)
    (zero : ∀ x x' : 𝓞 E, ShortOf (mid R D n) x → ShortOf (far R D n) x' →
      (x' : E) = a ^ (2^n : ℕ) * x → x = 0) :
    Saved R D n a c := by
  refine ⟨0,le_rfl, by unfold mid start; positivity,?_,?_⟩
  · intro x y x' y' hx _ hx' _ eq _
    rw [zero x x' hx hx' eq]; simp [ShortOf,house]
  · intro z hz
    obtain ⟨σ,hσ⟩ := peak (a ^ (D * n) * (z:E))
    rw [hσ, norm_le_zero_iff, map_eq_zero, mul_eq_zero] at hz
    simpa [ne] using hz

private theorem huge {b A : ℝ} (hb : 0 < b) (h : 1 < A) :
    ∀ᶠ n : ℕ in atTop, b ^ n < A ^ (2 ^ n : ℕ) := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ)<2 by norm_num)).mul_const
    (Real.log b)
  filter_upwards [t.eventually (gt_mem_nhds (by simpa using Real.log_pos h))] with n hn
  apply (Real.log_lt_log_iff (pow_pos hb _) (pow_pos (by linarith) _)).mp
  rw [Real.log_pow, Real.log_pow]
  change (n:ℝ)^1 / 2^n * Real.log b < Real.log A at hn
  rw [pow_one, div_mul_eq_mul_div, div_lt_iff₀' (by positivity)] at hn
  simpa

private theorem races {A : ℝ} (hR : 0 < R) (h : 1 < A) (D e : ℕ) :
    ∀ᶠ n : ℕ in atTop, mid R D n ^ e < A ^ (2 ^ n : ℕ) := by
  filter_upwards [huge (show 0 < ((3/2)*R^D)^e by positivity) h] with n hn
  rwa [mid, start, pow_mul, ← mul_pow, pow_right_comm]

private theorem norm_upper (x : 𝓞 E) (σ : E →+* ℂ) {B} (b : ShortOf B x) :
    (Algebra.norm ℤ x).natAbs ≤ ‖σ x‖ * B ^ (Module.finrank ℚ E - 1) := by
  have ub := norm_norm_le_norm_mul_house_pow (x:E) σ
  rw [← Algebra.coe_norm_int] at ub
  simpa [Int.norm_eq_abs] using ub.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (house_nonneg _) b _) (norm_nonneg _))

theorem overflow (hR : 0 < R) (ne : a ≠ 0) (σ : E →+* ℂ) (h : R < ‖σ a‖) (D c) :
    ∀ᶠ n in atTop, Saved R D n a c := by
  let d := Module.finrank ℚ E - 1
  filter_upwards [races hR ((one_lt_div hR).mpr h) D (d+1)] with n big
  apply vanish hR ne
  intro x x' hx hx' eq
  by_contra nx
  have unit : 1 ≤ ‖σ x‖ * mid R D n ^ d :=
    le_trans (by exact_mod_cast Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr nx))
      (norm_upper x σ hx)
  rw [div_pow, lt_div_iff₀ (by positivity)] at big
  have ub := (norm_embedding_le_house (x':E) σ).trans hx'
  rw [eq, map_mul, map_pow, norm_mul, norm_pow] at ub
  apply big.not_ge
  refine (le_mul_of_one_le_right (by positivity) unit).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ub (by unfold mid start; positivity)).trans ?_
  rw [far, pow_succ]
  exact le_of_eq (by ring)

open IsDedekindDomain HeightOneSpectrum

private theorem norm_lower (v : HeightOneSpectrum (𝓞 E)) (h : 1 < v.valuation E a)
    (k : ℕ) (x x' : 𝓞 E) (nx : x ≠ 0) (e : (x' : E) = a ^ k * x) :
    2 ^ k ≤ (Algebra.norm ℤ x).natAbs := by
  have q : WithZero.exp (1:ℤ) ≤ v.valuation E a := by
    have z := WithZero.exp_log (zero_lt_one.trans h).ne'
    rw [← z] at h ⊢
    rw [WithZero.exp_le_exp]
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    omega
  have d : v.asIdeal ^ k ∣ Ideal.span {x} := by
    rw [← intValuation_le_pow_iff_dvd, ← valuation_of_algebraMap (K := E),
      WithZero.exp_neg, ← one_div, le_div_iff₀' WithZero.exp_pos]
    have q' : WithZero.exp (k:ℤ) ≤ v.valuation E a ^ k := by
      rw [← nsmul_one, WithZero.exp_nsmul]
      exact pow_le_pow_left₀ WithZero.exp_pos.le q k
    change _ * v.valuation E (x:E) ≤ _
    refine (mul_le_mul_left q' _).trans ?_
    rw [← map_pow, ← map_mul, ← e]
    exact v.valuation_le_one x'
  have s := map_dvd Ideal.absNorm d
  rw [map_pow, Ideal.absNorm_span_singleton] at s
  have nz := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  have no := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
  exact le_trans (Nat.pow_le_pow_left (by omega) _)
    (Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr nx)) s)

theorem pole (hR : 0 < R) (ne : a ≠ 0) (h : ¬ IsIntegral ℤ a) (D c) :
    ∀ᶠ n in atTop, Saved R D n a c := by
  obtain ⟨v,hv⟩ : ∃ v : HeightOneSpectrum (𝓞 E), 1 < v.valuation E a := by
    by_contra! k
    obtain ⟨x,rfl⟩ := mem_integers_of_valuation_le_one E a k
    exact h x.property
  let d := Module.finrank ℚ E - 1
  filter_upwards [races hR (show (1:ℝ)<2 by norm_num) D (d+1)] with n big
  apply vanish hR ne
  intro x x' hx _ eq
  by_contra nx
  obtain ⟨σ,-⟩ := peak (x:E)
  apply big.not_ge
  refine le_trans (by exact_mod_cast norm_lower v hv _ x x' nx eq) ((norm_upper x σ hx).trans ?_)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right ((norm_embedding_le_house ..).trans hx)
    (by unfold mid start; positivity)

end Saved
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
