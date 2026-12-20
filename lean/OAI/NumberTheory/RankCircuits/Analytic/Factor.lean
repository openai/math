module

public import OAI.NumberTheory.RankCircuits.Analytic.Gauge
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real
open scoped ComplexConjugate

/-- Taylor coefficient at zero. -/
def T (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / n.factorial

private lemma fact_ne (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

lemma T_pow (x : ℂ) (j k : ℕ) :
    T (fun z ↦ (x+z)^j) k = (j.choose k : ℂ) * x^(j-k) := by
  rw [T, iteratedDeriv_comp_const_add k (·^j)]
  beta_reduce
  rw [add_zero, iteratedDeriv_pow,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [div_eq_iff (fact_ne _)]
  ring

lemma T_mul (n : ℕ) {f g : ℂ → ℂ} (hf : ContDiffAt ℂ n f 0) (hg : ContDiffAt ℂ n g 0) :
    T (f*g) n = ∑ q ∈ Finset.range (n+1), T f q * T g (n-q) := by
  unfold T
  rw [iteratedDeriv_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]
  rw [div_eq_iff (fact_ne _)]
  ring

lemma T_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) (h C : ℝ)
    (hb : ∀ z : ℂ, ‖z‖ = exp h → ‖f z‖ ≤ exp (C+n*h)) :
    ‖T f n‖ ≤ exp C := by
  rw [T, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (exp_pos h)
    hf.diffContOnCl (fun z hz ↦ hb z (by simpa using hz))).trans ?_
  rw [exp_add, exp_nat_mul]
  field_simp; exact le_rfl

lemma T_translate (y v : ℂ) (j k : ℕ) :
    T (fun z ↦ (y + v + z)^j) k =
      ∑ p ∈ Finset.range (j+1),
        ((j.choose p : ℂ) * v^(j-p)) * T (fun z ↦ (y + z)^p) k := by
  let F (p : ℕ) (z : ℂ) := ((j.choose p : ℂ) * v^(j-p)) * (y + z)^p
  have hf : ∀ p, ContDiffAt ℂ k (F p) 0 := by unfold F; intro; fun_prop
  have e : (fun z ↦ (y + v + z)^j) =
      fun z ↦ ∑ p ∈ Finset.range (j+1), F p z := by
    funext z
    rw [add_right_comm, add_pow]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold F; ring
  rw [e, T, iteratedDeriv_fun_sum (fun p _ ↦ hf p), Finset.sum_div]
  unfold F
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, T]
  ring

def atom (t : ℝ) (y : ℂ) (p : ℕ) (z : ℂ) :=
  (y+z)^p * Complex.exp (-(t * (conj y * z)))

def tail (t : ℝ) (y : ℂ) (z : ℂ) :=
  Complex.exp (t * (conj y * z))

/-- Middle of the shift, sandwiched between gauges. -/
def core (t g : ℝ) (y : ℂ) (p q : ℕ) :=
  (exp (-(G t (2*g) p) + G t g q) : ℂ) * T (atom t y p) q

/-- Input side: knows the forecast v after scaling down. -/
def left (t g r : ℝ) (v : ℂ) (j p : ℕ) :=
  (exp (r*j + G t (2*g) p) : ℂ) * ((j.choose p : ℂ) * v^(j-p))

def right (t g r : ℝ) (y : ℂ) (k q : ℕ) :=
  (exp (-r*k - G t g q) : ℂ) * T (tail t y) (k-q)

lemma factor {t g r : ℝ} {y v x : ℂ} (hx : x = exp r * (y + v)) (j k : ℕ) :
    (j.choose k : ℂ) * x^(j-k) =
      ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
        core t g y p q * left t g r v j p * right t g r y k q := by
  have e : (j.choose k : ℂ) * x^(j-k) =
      exp (r * (j-k : ℝ)) * T (fun z ↦ (y + v + z)^j) k := by
    rw [T_pow, hx, mul_pow]
    rcases le_or_gt k j with h|h
    · rw [← Nat.cast_sub h, mul_comm r, exp_nat_mul, Complex.ofReal_pow]
      ring
    · rw [Nat.choose_eq_zero_of_lt h]
      simp
  rw [e, T_translate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have ep : (fun z ↦ (y + z)^p) = atom t y p * tail t y := by
    funext z
    rw [Pi.mul_apply, atom, tail, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  rw [ep, T_mul k (by unfold atom; fun_prop) (by unfold tail; fun_prop),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have eg : exp (r * (j-k : ℝ)) =
      exp (-(G t (2*g) p) + G t g q) * exp (r*j + G t (2*g) p) *
        exp (-r*k - G t g q) := by
    rw [← exp_add, ← exp_add]
    congr 1; ring
  rw [eg, Complex.ofReal_mul, Complex.ofReal_mul, core, left, right]
  ring

variable {t g : ℝ}

attribute [local cash_rule rhs] Real.exp_pos

/-- Middle cost exactly captures phase cancellation. -/
lemma core_bound (ht : 0 < t) (hg : 10 ≤ g) {y : ℂ} (hy : ‖y‖ ≤ 2 * exp g)
    (p q : ℕ) :
    ‖core t g y p q‖ ≤ exp (t * (‖y‖^2 + exp (-g))/2) := by
  obtain ⟨h, hh, he⟩ := G_support ht (show 0 ≤ g by cash) q
  rw [core, norm_mul, Complex.norm_of_nonneg (exp_pos _).le,
    ← le_div_iff₀' (exp_pos _), ← exp_sub]
  refine T_bound (by unfold atom; fun_prop) q h _ (fun z hz ↦ ?_)
  have e : ‖y+z‖^2 = ‖z‖^2 + ‖y‖^2 + 2 * (conj y * z).re := by
    rw [add_comm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_add, mul_comm z]
  have bd : ‖y + z‖ ≤ exp (2*g) := by
    rw [two_mul, exp_add]
    cash [norm_add_le y z, exp_le_exp.mpr (show h ≤ g by cash), add_one_le_exp g]
  rw [atom, norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]
  refine (mul_le_mul_of_nonneg_right
    (pow_bound ht (by cash) p (norm_nonneg _) bd) (exp_pos _).le).trans ?_
  rw [e, hz, ← exp_add, exp_le_exp, he]
  cash only [ht, exp_le_exp.mpr (show -(2*g) ≤ -g by cash)]

lemma right_bound (ht : 0 < t) (hg : 10 ≤ g) (r : ℝ)
    {y : ℂ} (hy : ‖y‖ ≤ 2 * exp g) {q k : ℕ} (hq : q ≤ k) :
    ‖right t g r y k q‖ ≤ exp (3*g*(k-q : ℝ) +
      (-r*k - G t g k + t * (2*exp (-g)))) := by
  rw [right, norm_mul, Complex.norm_of_nonneg (exp_pos _).le,
    ← le_div_iff₀' (exp_pos _), ← exp_sub]
  refine T_bound (by unfold tail; fun_prop) _ (-g-g) _ (fun z hz ↦ ?_)
  have h : (conj y * z).re ≤ 2 * exp (-g) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, hz, exp_sub]
    cash
  rw [tail, Complex.norm_exp, Complex.re_ofReal_mul, exp_le_exp, Nat.cast_sub hq]
  cash [G_lip ht (show 0 ≤ g by cash) hq]

lemma choose_bound (g : ℝ) {p j : ℕ} (hp : p ≤ j) :
    (j.choose p : ℝ) ≤ exp (j * exp (-g) + g * (j-p : ℝ)) := by
  rw [← sub_neg_eq_add, neg_mul_eq_neg_mul, mul_comm (-g), ← Nat.cast_sub hp, exp_sub,
    le_div_iff₀ (exp_pos _), exp_nat_mul, exp_nat_mul]
  refine le_trans (b := (1 + exp (-g))^j) ?_ (by
    gcongr; cash [add_one_le_exp (exp (-g))])
  rw [add_pow]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)))
  rw [one_pow, one_mul, mul_comm]

lemma left_bound (ht : 0 < t) (hg : 10 ≤ g) (r : ℝ)
    {v : ℂ} {d : ℝ} (hv : ‖v‖ ≤ exp (d - 3*g)) {p j : ℕ} (hp : p ≤ j) :
    ‖left t g r v j p‖ ≤ exp (d * (j-p : ℝ) +
      (r*j + G t (2*g) j + j * exp (-g))) := by
  rw [left, norm_mul, Complex.norm_of_nonneg (exp_pos _).le, norm_mul,
    Complex.norm_natCast, norm_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (choose_bound g hp)
    (pow_le_pow_left₀ (norm_nonneg _) hv _) (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, Nat.cast_sub hp, ← exp_add, ← exp_add, exp_le_exp]
  cash [G_lip ht (show 0 ≤ 2*g by cash) hp]

end OAI.NumberTheory.RankCircuits.GScan
