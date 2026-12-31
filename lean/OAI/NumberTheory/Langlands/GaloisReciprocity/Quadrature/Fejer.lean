module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.PowerMix
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Polygon

/-!
# Fejer majorant

Dyadic cap on polygon degree. Pay for each increment, when
doubling the cap, by one Fejer polynomial. Mixed averages
thus cost O(log cap).
-/

@[expose] public section

noncomputable section

open Function Filter Finset
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


def capped (d : ℕ) (z : Circle) : ℝ := min (4 * 2^d) (degree z)

namespace Fejer

open Real

def kernel (n : ℕ) (z : Circle) :=
  energy (fun i : Fin n => z^i.val) / n

variable {n T : ℕ} {z : Circle}

theorem near (hn : 0 < n) (h : (n:ℝ) * angle z ≤ π / 3) :
    (n:ℝ) / 4 ≤ kernel n z := by
  have term (i : Fin n) : 1/2 ≤ horizontal (z^i.val) := by
    have e : z^i.val = Circle.exp (i.val * (z:ℂ).arg) := by
      rw [← nsmul_eq_mul,Circle.exp_nsmul,Circle.exp_arg]
    rw [e,horizontal,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,← Real.cos_abs,
      ← cos_pi_div_three]
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i.val:ℝ))]
    exact (mul_le_mul_of_nonneg_right
      (by exact_mod_cast i.isLt.le) (abs_nonneg _)).trans h
  rw [kernel,le_div_iff₀ (by positivity),show (n:ℝ)/4*n = ((n:ℝ)*(1/2))^2 by ring]
  refine le_trans ?_ (energy_ge _)
  gcongr
  simpa using sum_le_sum (s := univ) (fun i _ => term i)


theorem step (d) (z : Circle) :
    capped (d+1) z ≤ capped d z + 16 * kernel (2^d) z := by
  unfold capped
  rcases le_total (degree z : ℝ) (4*2^d) with h|h
  · rw [min_eq_right h]
    refine min_le_of_right_le (le_add_of_nonneg_right ?_)
    exact mul_nonneg (by norm_num) (div_nonneg (energy_nonneg _) (by positivity))
  have ang : (((2^d:ℕ):ℝ) * angle z ≤ π / 3) := by
    push_cast
    rcases le_or_gt (angle z) 0 with a|a
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) a).trans (by positivity)
    have : 3 * 2^d ≤ π / angle z := by
      linarith [degree_le z, one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := d)]
    linarith [(le_div_iff₀ a).mp this]
  have low := near (by positivity) ang
  push_cast at low
  rw [min_eq_left h,pow_succ]
  exact min_le_of_left_le (by linarith)

variable {I : Type} [Fintype I] [Nonempty I] {w : I → Circle}

private theorem cross (mix : Mixed w T) (nt : n ≤ T) (a b : Fin n) :
    𝔼 i, horizontal (w i ^ a.val / w i ^ b.val) ≤
      (if b = a then 1 else 0) + 16 / T := by
  have one (a b : Fin n) (h : b < a) :
      𝔼 i, horizontal (w i ^ a.val / w i ^ b.val) ≤ 16 / T := by
    simp_rw [div_eq_mul_inv,← pow_sub _ (h.le : b.val ≤ a.val)]
    exact mix _ ⟨by omega,by omega⟩

  rcases lt_trichotomy b a with h|rfl|h
  · rw [ite_eq_right h.ne,zero_add]; exact one _ _ h
  · simp [horiz_one]
    positivity
  rw [ite_eq_right h.ne',zero_add]
  refine (expect_congr rfl (fun i _ => ?_)).le.trans (one _ _ h)
  rw [← horiz_inv, inv_div]

theorem pay (mix : Mixed w T) (hn : 0 < n) (nt : n ≤ T) :
    𝔼 i, kernel n (w i) ≤ 17 := by
  have tp := hn.trans_le nt
  unfold kernel
  rw [← expect_div,div_le_iff₀' (by positivity)]
  simp_rw [energy_eq,expect_sum_comm]
  refine (sum_le_sum (fun a _ => sum_le_sum (fun b _ => cross mix nt a b))).trans ?_
  simp_rw [sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : (n:ℝ) * (16/T) ≤ 16 := by
    field_simp; exact_mod_cast nt
  nlinarith

theorem budget (mix : Mixed w T) {d : ℕ} (dt : 2^d ≤ T) :
    𝔼 i, capped d (w i) ≤ 4 + 272 * d := by
  induction d with
  | zero =>
    norm_num
    exact expect_le univ_nonempty (fun _ _ => min_le_of_left_le (by norm_num))
  | succ d ih =>
    rw [pow_succ] at dt
    have h : 2^d ≤ T := by omega
    refine (expect_le_expect (fun i _ => step d (w i))).trans ?_
    rw [expect_add_distrib,← mul_expect]
    push_cast; linarith [ih h,pay mix (by positivity) h]

end Fejer

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
