module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Disc
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Splitting the kernel at a p-adic place

For a small p-adic logarithm `l` of `α`, shift roots to roots of unity and
replace `Q` with `Q(x) exp(-lx)` (using Taylor truncation for the last factor).
The move at the split point matches the original after gauge by through-`l`
translation, up to an exponentially small error. Crucially:

* the error **does not** depend on the larger interpolation length at the split point;
* parameter sizes are needed only on the source;
* by integrality after the scaling in both parameterizations (which need not
  match; at the target scaling is irrelevant), we can work through a full
  product of moves without error amplification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Finset Polynomial
open IsUltrametricDist

section Ultrametric

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

structure PCong (t : ℕ) (x y : K) : Prop where
  le : ‖x‖ ≤ 1
  error : ‖x - y‖ ≤ Real.exp (-t)

namespace PCong
variable {t : ℕ} {x y z w : K}

omit [IsUltrametricDist K] in
theorem refl (h : ‖x‖ ≤ 1) : PCong t x x := ⟨h, by simp; positivity⟩

omit [IsUltrametricDist K] in
theorem zero : PCong t (0:K) 0 := refl (by simp)

theorem right (h : PCong t x y) : ‖y‖ ≤ 1 := by
  rw [← sub_sub_cancel x y, sub_eq_add_neg]
  exact (norm_add_le_max ..).trans (max_le h.le (by
    rw [norm_neg]
    exact h.error.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))

theorem add (h : PCong t x y) (h' : PCong t z w) : PCong t (x+z) (y+w) where
  le := (norm_add_le_max ..).trans (max_le h.le h'.le)
  error := by
    rw [add_sub_add_comm]
    exact (norm_add_le_max ..).trans (max_le h.error h'.error)

theorem mul (h : PCong t x y) (h' : PCong t z w) : PCong t (x*z) (y*w) where
  le := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) h.le).trans h'.le)
  error := by
    rw [show x*z-y*w=(x-y)*z+y*(z-w) by ring]
    refine (norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · exact (mul_le_of_le_one_right (norm_nonneg _) h'.le).trans h.error
    · exact (mul_le_of_le_one_left (norm_nonneg _) h.right).trans h'.error

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → K} (h : ∀ i ∈ s, PCong t (f i) (g i)) :
    PCong t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero : PCong t (0 : K) 0)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    rw [forall_mem_insert] at h
    exact h.1.add (ih h.2)

variable {I J L : Type*}

def Mat (t : ℕ) (A B : Matrix I J K) : Prop := ∀ i j, PCong t (A i j) (B i j)

omit [IsUltrametricDist K] in
theorem Mat.refl {A : Matrix I J K} (h : ∀ i j, ‖A i j‖ ≤ 1) : Mat t A A :=
  fun i j => PCong.refl (h i j)

theorem Mat.mul [Fintype J] {A B : Matrix I J K} {C D : Matrix J L K}
    (h : Mat t A B) (h' : Mat t C D) : Mat t (A*C) (B*D) :=
  fun _ _ => PCong.sum fun _ _ => (h _ _).mul (h' _ _)

theorem Mat.sum {s : Finset L} {A B : L → Matrix I J K} (h : ∀ i ∈ s, Mat t (A i) (B i)) :
    Mat t (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact PCong.sum fun k hk => h k hk i j

end PCong

variable (K) in
def integers : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := show ‖(0:K)‖ ≤ 1 by simp
  one_mem' := show ‖(1:K)‖ ≤ 1 by simp
  neg_mem' {x} hx := (norm_neg x).trans_le hx
  add_mem' hx hy := (norm_add_le_max ..).trans (max_le hx hy)
  mul_mem' hx hy := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)

theorem of_pow_mem_integers {n : ℕ} (x : K) (hn : 0 < n) (h : x^n ∈ integers K) :
    x ∈ integers K := by
  show ‖x‖ ≤ 1
  change ‖x ^ n‖ ≤ 1 at h
  rw [norm_pow] at h
  by_contra! hh
  exact not_le.mpr (one_lt_pow₀ hh hn.ne') h

end Ultrametric

namespace Flow
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem jet_pCong {t : ℕ} {P Q : K[X]}
    (h : ∀ i < Fintype.card Z, PCong t (P.coeff i) (Q.coeff i)) :
    PCong.Mat t (F.jet P) (F.jet Q) := by
  intro i j
  rw [jet_apply, jet_apply]
  exact PCong.sum fun a ha =>
    (h _ (mem_range.mp ha)).mul (.refl (F.gen_power_mem (integers K) a i j))

theorem step_integral {x : K} (hx : ‖x‖ ≤ 1) (i j : Z) : ‖F.step x i j‖ ≤ 1 :=
  F.map_apply (integers K).subtype ⟨x,hx⟩ i j ▸ (F.step (⟨x,hx⟩ : integers K) i j).property

end Flow

theorem coeff_expPoly_comp {K : Type*} [Field K] [CharZero K] (x z : K) (h t : ℕ) :
    ((expPoly t x).comp (X + C z)).coeff h =
      x^h / h.factorial * ∑ j ∈ range (t-h), (x*z)^j / j.factorial := by
  simp only [expPoly, pref, Polynomial.sum_comp, finsetSum_coeff,
    ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul,
    coeff_X_add_C_pow]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih]
    by_cases ht : h ≤ t
    · rw [show t+1-h = t-h+1 by omega, sum_range_succ, mul_add]
      congr 1
      rw [Nat.cast_choose K ht, mul_pow,
        show x^t = x^h * x^(t-h) by rw [← pow_add, Nat.add_sub_of_le ht]]
      have fact : (t.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
      field_simp
    · rw [show t+1-h = t-h by omega, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
        mul_zero, mul_zero, add_zero]

namespace PBridge

open PadicComplex
open NormedSpace (exp)

variable {p : ℕ} [hp : Fact p.Prime]

def Small (x : ℂ_[p]) : Prop :=
  ‖x‖ ≤ Real.exp (-1) * expRadius p

namespace Small
variable {x y : ℂ_[p]}

theorem of_bound (h : ‖x‖ ≤ ((p : ℝ)^4)⁻¹) : Small x := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have he : Real.exp 1 ≤ (p : ℝ)^3 := by
    calc Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      _ ≤ (2 : ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr
  rw [show (4 : ℕ) = 3+1 by rfl, pow_succ, mul_inv] at h
  rw [Small, Real.exp_neg]
  exact h.trans (mul_le_mul (inv_anti₀ (by positivity) he) (inv_p_le_expRadius p)
    (by positivity) (by positivity))

theorem lt (h : Small x) : ‖x‖ < expRadius p :=
  h.trans_lt (mul_lt_of_lt_one_left (expRadius_pos p)
    (Real.exp_lt_one_iff.mpr (by norm_num)))

theorem le_one (h : Small x) : ‖x‖ ≤ 1 := (h.lt.trans (expRadius_lt_one p)).le

theorem neg (h : Small x) : Small (-x) := (norm_neg _).trans_le h

theorem mul_right (h : Small x) (hy : ‖y‖ ≤ 1) : Small (x*y) :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans h)

theorem norm_exp_le (h : Small x) : ‖exp x‖ ≤ 1 := by
  rw [← sub_add_cancel (exp x) 1]
  refine (norm_add_le_max ..).trans (max_le ?_ (norm_one.le))
  exact (LogTheory.norm_exp_sub_one h.lt).trans_le h.le_one

theorem exp_add (hx : Small x) (hy : Small y) : exp (x+y) = exp x * exp y :=
  LogTheory.exp_add hx.lt hy.lt

theorem exp_nat_mul (h : Small x) (n : ℕ) : exp (n*x) = exp x ^ n :=
  LogTheory.exp_nat_mul h.lt n

theorem mul_exp_neg (h : Small x) : exp x * exp (-x) = 1 := by
  rw [← h.exp_add h.neg, add_neg_cancel, NormedSpace.exp_zero]

theorem exp_neg (h : Small x) : exp (-x) = (exp x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right h.mul_exp_neg).symm

theorem norm_exp_inv_le (h : Small x) : ‖(exp x)⁻¹‖ ≤ 1 := by
  rw [← h.exp_neg]; exact h.neg.norm_exp_le

theorem norm_coeff (h : Small x) (n : ℕ) :
    ‖x^n / n.factorial‖ ≤ Real.exp (-n) := by
  have hf : (n.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr hf),
    ← mul_neg_one (n : ℝ), Real.exp_nat_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) h n).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (LogTheory.le_norm_factorial p _ n))
    (by positivity)
  exact pow_le_pow_of_le_one (expRadius_pos _).le (expRadius_lt_one _).le (by omega)

theorem norm_error (h : Small x) (t : ℕ) :
    ‖exp x - ∑ n ∈ range t, x^n / n.factorial‖ ≤ Real.exp (-t) := by
  have hs := (hasSum_nat_add_iff' (f := fun n => x^n / n.factorial) t).mpr (hasSum_exp h.lt)
  refine LogTheory.norm_hasSum_le hs
    (by positivity) (fun n => (h.norm_coeff (n+t)).trans ?_)
  gcongr; omega

theorem norm_mul_error (h : Small x) (t : ℕ) :
    ‖1 - exp x * ∑ n ∈ range t, (-x)^n / n.factorial‖ ≤ Real.exp (-t) := by
  rw [← h.mul_exp_neg, ← mul_sub]
  exact (norm_mul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h.norm_exp_le).trans (h.neg.norm_error t))

end Small

def adjust (t : ℕ) (l z : ℂ_[p]) : (ℂ_[p])[X] :=
  C (exp (l*z)) * (expPoly t (-l)).comp (X + C z)

variable {l z : ℂ_[p]}

theorem adjust_coeff (hl : Small l) (hz : ‖z‖ ≤ 1) (t h : ℕ) :
    PCong t ((-l)^h / h.factorial) ((adjust t l z).coeff h) := by
  refine ⟨(hl.neg.norm_coeff h).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))), ?_⟩
  rw [adjust, coeff_C_mul, coeff_expPoly_comp, neg_mul, mul_left_comm,
    ← mul_one_sub]
  refine (norm_mul_le ..).trans ((mul_le_mul (hl.neg.norm_coeff h)
    ((hl.mul_right hz).norm_mul_error (t-h)) (norm_nonneg _) (by positivity)).trans ?_)
  rw [← Real.exp_add, ← neg_add, Real.exp_le_exp, neg_le_neg_iff]
  exact_mod_cast (show t ≤ h + (t-h) by omega)

variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem adjust_jet (hl : Small l) (hz : ‖z‖ ≤ 1) (t : ℕ) :
    PCong.Mat t (F.step (-l)) (F.jet (adjust t l z)) := by
  rw [← F.jet_expPoly le_rfl]
  refine F.jet_pCong (fun i hi => ?_)
  rw [expPoly, coeff_pref _ hi]
  exact adjust_coeff hl hz t i

open Kernel

variable {n m : ℕ} {y y' : ℂ_[p]}

def point (p : ℕ) [Fact p.Prime] (a : Fin n) (j : Fin m) : ℂ_[p] :=
  coord a + (j.val : ℂ_[p])

theorem norm_point (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (a : Fin n) (j : Fin m) :
    ‖point p a j‖ ≤ 1 := by
  show point p a j ∈ integers _
  rw [point, coord, div_eq_mul_inv]
  exact add_mem (mul_mem (natCast_mem _ _) hn) (natCast_mem _ _)

theorem exp_point (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l)
    (a : Fin n) (j : Fin m) :
    exp (l * point p a j) = exp (l / n) ^ a.val * exp l ^ j.val := by
  have ha : Small (l / (n : ℂ_[p])) := by rw [div_eq_mul_inv]; exact hl.mul_right hn
  rw [show l * point p a j = (l/n)*a.val + l*j.val by unfold point coord; ring,
    (ha.mul_right (natCast_mem (integers _) _)).exp_add
      (hl.mul_right (natCast_mem (integers _) _)),
    mul_comm (l/n), mul_comm l, ha.exp_nat_mul, hl.exp_nat_mul]

theorem split_term (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l)
    (hy : y = y' * exp (l / n)) (t : ℕ) (Q : (ℂ_[p])[X]) (i k j : Fin m) (a : Fin n) :
    term 1 (expPoly t (-l) * Q) y' i k a j =
      adjust t l (point p a j) * term (exp l) Q y i k a j := by
  have hwt : weight y' a =
      exp (l * point p a j) * (weight y a * (exp l)⁻¹ ^ j.val) := by
    have ha : Small (l / (n : ℂ_[p])) := by rw [div_eq_mul_inv]; exact hl.mul_right hn
    rw [weight, weight, exp_point hn hl, hy, mul_inv, mul_pow]
    have cancel {x : ℂ_[p]} (hx : Small x) (b : ℕ) : exp x ^ b * (exp x)⁻¹ ^ b = 1 := by
      rw [← mul_pow, ← hx.exp_neg, hx.mul_exp_neg, one_pow]
    conv_lhs => rw [← mul_one (y'⁻¹ ^ a.val), ← cancel ha a.val]
    conv_lhs => rw [← mul_one (_ / _), ← cancel hl j.val]
    ring
  have hz : shift a + (j.val : (ℂ_[p])[X]) = X + C (point p a j) := by
    rw [point, _root_.map_add, _root_.map_natCast, shift, add_assoc]
  rw [term_poly_mul, hz, adjust, term, term, layer, layer, hwt, inv_one, one_pow, _root_.map_one,
    one_mul, _root_.map_mul, _root_.map_mul]
  simp only [mul_comp, C_comp]
  ring

theorem split_block (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l) (d t : ℕ)
    {T : ℕ} {u : Fin T → ℂ_[p]} (hu : ∀ i, ‖u i‖ ≤ 1)
    (hy : y = y' * exp (l / n)) (hr : y ^ n = exp l) (i k : Fin m) :
    let Q := param (scale n m T (Fintype.card Z) d) u
    PCong.Mat t
      (F.step (-l) * block F n (exp l) Q y i k)
      (block F n 1 (expPoly t (-l) * Q) y' i k) := by
  dsimp only
  simp only [block, Finset.mul_sum]
  refine PCong.Mat.sum fun a _ => PCong.Mat.sum fun j _ => ?_
  rw [split_term hn hl hy, _root_.map_mul]
  refine (adjust_jet F hl (norm_point hn a j) t).mul (PCong.Mat.refl fun z z' => ?_)
  have hs : ∀ i, u i ∈ integers _ := hu
  exact term_mem F of_pow_mem_integers hs (.of_mem hl.norm_exp_inv_le) hr i k j a z z'

end PBridge

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
