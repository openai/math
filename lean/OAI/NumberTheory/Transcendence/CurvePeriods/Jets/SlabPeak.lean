module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.Rify

/-! # An integer-valued peak polynomial

Ingredient in multivariate slab interpolation for P6. We construct a low-degree
integer-valued polynomial on the interval `[-D,D]` which
* kills `0 < |z| ≤ cD`, and
* is exponentially small for `|z| ≥ αD`,
with controlled size everywhere.

Degree is used only for vanishing high-order finite differences, so we work
directly with functions and bound their degrees in that sense.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Slab

open Real (exp)
open fwdDiff

section degree

variable {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]

def Degree (f : G → ℤ) (h : G) (d : ℝ) : Prop :=
  ∀ n : ℕ, d < n → Δ_[h]^[n] f = 0

namespace Degree

variable {f g : G → ℤ} {h : G} {d e : ℝ}

lemma mono (hf : Degree f h d) (hle : d ≤ e) : Degree f h e :=
  fun n hn => hf n (hle.trans_lt hn)

lemma comp (hf : Degree f h d) (p : H → G) (k : H) (hk : ∀ x, p (x+k) = p x + h) :
    Degree (fun x => f (p x)) k d := by
  have t : Function.Semiconj (fun m : G → ℤ => fun x => m (p x)) Δ_[h] Δ_[k] := by
    intro m
    ext x
    simp [fwdDiff, hk]
  intro n hn
  rw [← t.iterate_right, hf n hn]
  rfl

lemma shift (hf : Degree f h d) (z : G) :
    Degree (fun x => f (x + z)) h d :=
  hf.comp _ _ fun _ => add_right_comm ..

lemma diff (hf : Degree f h d) : Degree (Δ_[h] f) h (d-1) := by
  intro n hn
  rw [← Function.iterate_succ_apply]
  apply hf
  push_cast
  linarith

lemma zero (h : G) (d : ℝ) : Degree (0 : G → ℤ) h d := by
  intro n _
  rw [← fwdDiff_aux.coe_fwdDiffₗ_pow, map_zero]

lemma invariant (f : G → ℤ) (h : G) (hf : ∀ x, f (x+h) = f x) : Degree f h 0 := by
  have e : Δ_[h] f = 0 := by ext; simp [fwdDiff, hf]
  rintro (_|n) hn
  · simp at hn
  · rw [Function.iterate_succ_apply, e]
    exact zero h (-1) n (by linarith)

lemma smul (hf : Degree f h d) (a : ℤ) : Degree (a • f) h d := by
  intro n hn
  rw [fwdDiff_iter_const_smul, hf n hn, smul_zero]

lemma sum {ι : Type*} (s : Finset ι) (a : ι → G → ℤ)
    (ha : ∀ i ∈ s, Degree (a i) h d) : Degree (∑ i ∈ s, a i) h d := by
  intro n hn
  rw [fwdDiff_iter_finsetSum]
  exact Finset.sum_eq_zero fun i hi => ha i hi n hn

lemma mul (hf : Degree f h d) (hg : Degree g h e) : Degree (f * g) h (d+e) := by
  intro n
  induction n generalizing d e f g with
  | zero =>
    intro hn
    push_cast at hn
    have : d < 0 ∨ e < 0 := by contrapose! hn; linarith
    rw [Function.iterate_zero_apply]
    rcases this with hd|he
    · rw [show f = 0 from hf 0 (by simpa), zero_mul]
    · rw [show g = 0 from hg 0 (by simpa), mul_zero]
  | succ n ih =>
    intro hn
    have : Δ_[h] (f * g) = (fun x => f (x+h)) * Δ_[h] g + Δ_[h] f * g := by
      ext
      simp only [fwdDiff, Pi.add_apply, Pi.mul_apply]
      ring
    push_cast at hn
    rw [Function.iterate_succ_apply, this, fwdDiff_iter_add,
      ih (hf.shift h) hg.diff (by linarith), ih hf.diff hg (by linarith), add_zero]

end Degree

end degree

private def bump (a : ℤ) (k : ℕ) (z : ℤ) : ℤ :=
  Ring.choose (z+a) k * Ring.choose (-(z + -a)) k

private lemma degree_bump (a : ℤ) (k : ℕ) : Degree (bump a k) 1 (2*k) := by
  have h (k : ℕ) : Degree (fun z : ℤ => Ring.choose z k) 1 k := by
    induction k with
    | zero =>
      simp only [Ring.choose_zero_right, Nat.cast_zero]
      exact Degree.invariant _ _ fun _ => rfl
    | succ k ih =>
      rintro (_|n) hn
      · simp at hn; linarith
      · have e : Δ_[1] (fun z : ℤ => Ring.choose z (k+1)) =
            fun z => Ring.choose z k := by
          ext z
          simp [fwdDiff, Ring.choose_succ_succ]
        rw [Function.iterate_succ_apply, e]
        exact ih n (by simpa using hn)
  rw [two_mul]
  refine ((h k).shift a).mul ?_
  simp_rw [Ring.choose_neg, sub_eq_add_neg, add_assoc]
  exact ((h k).shift _).smul _


private lemma nat_choose_bound (n k : ℕ) {t : ℝ} (ht : 0 < t) :
    (n.choose k : ℝ) ≤ exp (t * n + (1/t) * k) := by
  by_cases h : n < k
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
    positivity
  have b : t ^ k * (n.choose k : ℝ) ≤ (t+1)^n := by
    rw [add_pow]
    simpa using Finset.single_le_sum (f := fun i => t ^ i * 1^(n-i) * (n.choose i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (show k < n+1 by omega))
  calc
    _ = (t ^ k * (n.choose k : ℝ)) * (1/t)^k := by rw [div_pow, one_pow]; field_simp
    _ ≤ (exp t)^n * (exp (1/t))^k := by
      gcongr
      · exact b.trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
      · linarith [Real.add_one_le_exp (1/t)]
    _ = _ := by rw [Real.exp_add, mul_comm t, mul_comm (1/t), Real.exp_nat_mul, Real.exp_nat_mul]

private lemma choose_norm_of_nonneg (z : ℤ) (k : ℕ) (hz : 0 ≤ z) :
    ‖Ring.choose z k‖ = z.toNat.choose k := by
  nth_rw 1 [← Int.toNat_of_nonneg hz]
  rw [Ring.choose_natCast]
  simp

private lemma choose_bound (z : ℤ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖Ring.choose z k‖ ≤ exp (t * (‖z‖+k) + (1/t) * k) := by
  by_cases hz : 0 ≤ z
  · rw [choose_norm_of_nonneg z k hz]
    refine (nat_choose_bound _ _ ht).trans ?_
    gcongr
    have e := Int.toNat_of_nonneg hz
    rify at e
    rw [e, Int.norm_eq_abs]
    exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  · have hu (u : ℤˣ) (x : ℤ) : ‖u • x‖ = ‖x‖ := by
      rcases Int.units_eq_one_or u with rfl|rfl <;> simp
    nth_rw 1 [← neg_neg z]
    have hz' : 0 ≤ -z + k - 1 := by omega
    rw [Ring.choose_neg, hu, choose_norm_of_nonneg _ _ hz']
    refine (nat_choose_bound _ _ ht).trans ?_
    gcongr
    have e := Int.toNat_of_nonneg hz'
    rify at e
    rw [e, Int.norm_eq_abs]
    linarith [neg_le_abs (z : ℝ)]

private lemma bump_bound (a : ℤ) (k : ℕ) (z : ℤ) {D t : ℝ} (ht : 0 < t)
    (ha : ‖a‖ ≤ 4*D) (hk : (k : ℝ) ≤ D) (hz : ‖z‖ ≤ D) :
    ‖bump a k z‖ ≤ exp (12*t*D + 2*(1/t)*k) := by
  unfold bump
  rw [norm_mul]
  refine (mul_le_mul (choose_bound _ _ ht) (choose_bound _ _ ht)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, norm_neg]
  have hc : (‖z+a‖+k) + (‖z + -a‖+k) ≤ 12*D := by
    linarith [norm_add_le z a, norm_add_le z (-a), norm_neg a]
  linarith only [mul_le_mul_of_nonneg_left hc ht.le]

private lemma desc_prod (z : ℤ) (k : ℕ) (hz : (k : ℤ) ≤ z) :
    (k.factorial : ℝ) * ‖Ring.choose z k‖ =
      ∏ i ∈ Finset.range k, ((z : ℝ) - i) := by
  rw [choose_norm_of_nonneg z k (by omega), ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod]
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.cast_sub (by omega)]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by omega)

private lemma bump_decay {a z : ℤ} {k : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hle : ‖z‖ + k ≤ (a : ℝ)) (hz : s*a ≤ ‖z‖) :
    ‖bump a k z‖ ≤ ‖bump a k 0‖ * exp (k * (-(s^2))) := by
  rw [Int.norm_eq_abs] at hle hz
  have ha : (k : ℤ) ≤ a := by rify; linarith [abs_nonneg (z : ℝ)]
  have hp : (k : ℤ) ≤ z+a := by rify; linarith [neg_le_abs (z : ℝ)]
  have hm : (k : ℤ) ≤ -(z + -a) := by rify; linarith [le_abs_self (z : ℝ)]
  have hf : (0 : ℝ) < k.factorial := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hf hf)
  simp only [bump, norm_mul, zero_add, neg_neg]
  rw [← mul_assoc _ _ (exp _)]
  rw [mul_mul_mul_comm (k.factorial : ℝ), desc_prod _ k hp, desc_prod _ k hm]
  rw [mul_mul_mul_comm (k.factorial : ℝ), desc_prod _ k ha]
  rw [Real.exp_nat_mul, show exp (-(s^2)) ^ k =
    ∏ _i ∈ Finset.range k, exp (-(s^2)) by simp]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show (i : ℤ) ≤ z+a by omega)))
      (sub_nonneg.mpr (by exact_mod_cast (show (i : ℤ) ≤ -(z + -a) by omega)))
  · intro i hi
    rw [Finset.mem_range] at hi
    have ia : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show (i : ℤ) ≤ a by omega)
    have le : (s*(a-i))^2 ≤ |(z : ℝ)|^2 := by
      apply pow_le_pow_left₀ (mul_nonneg hs (sub_nonneg.mpr ia))
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hs).trans hz
    rw [sq_abs] at le
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (mul_self_nonneg _))
    linarith only [le]

private lemma bump_kill (k : ℕ) (z : ℤ) (hz : ‖z‖ ≤ k) (hne : z ≠ 0) :
    bump k k z = 0 := by
  have hz' : -(k : ℤ) ≤ z ∧ z ≤ k := by
    rw [← abs_le]
    rw [Int.norm_eq_abs] at hz
    exact_mod_cast hz
  have zero (a : ℤ) (ha : 0 ≤ a) (hl : a < k) : Ring.choose a k = 0 := by
    rw [← Int.toNat_of_nonneg ha, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  unfold bump
  rcases lt_or_gt_of_ne hne with h|h
  · exact mul_eq_zero_of_left (zero _ (by omega) (by omega)) _
  · exact mul_eq_zero_of_right _ (zero _ (by omega) (by omega))

private lemma bump_at_zero (a k : ℕ) :
    bump a k 0 = (a.choose k : ℤ)^2 := by
  simp [bump, Ring.choose_natCast, sq]

theorem peak {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ e > (0 : ℝ), ∃ B : ℝ, ∀ D : ℝ, B ≤ D →
      ∃ f : ℤ → ℤ, f 0 ≠ 0 ∧ Degree f 1 (δ*D) ∧
        (∀ z, ‖z‖ ≤ D → ‖f z‖ ≤ exp (28*D)) ∧
        (∀ z, ‖z‖ ≤ c*D → z ≠ 0 → f z = 0) ∧
        (∀ z, ‖z‖ ≤ D → α*D ≤ ‖z‖ → ‖f z‖ ≤ ‖f 0‖ * exp (-e*D)) := by
  let s := α/4
  have hs : 0 < s := by positivity
  let e := s^2 * δ / 32
  have he : 0 < e := by positivity
  let t := e/24
  have ht : 0 < t := by positivity
  let c := min (δ/8) (e*t/4)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, e, he, max 1 (16/δ), ?_⟩
  intro D hD
  obtain ⟨hD1, hDδ⟩ := max_le_iff.mp hD
  have hD0 : 0 < D := by linarith only [hD1]
  rw [div_le_iff₀ hδ] at hDδ
  let a := ⌈2*D⌉₊
  have ha₁ : 2*D ≤ (a : ℝ) := Nat.le_ceil _
  have ha₂ : (a : ℝ) ≤ 4*D := by
    calc (a : ℝ) ≤ 2*D+1 := (Nat.ceil_lt_add_one (by positivity)).le
         _ ≤ _ := by linarith only [hD1]
  let k := ⌈δ*D/16⌉₊
  have hk₁ : δ*D/16 ≤ (k : ℝ) := Nat.le_ceil _
  have hk₂ : (k : ℝ) ≤ δ/8*D := by
    calc (k : ℝ) ≤ δ*D/16+1 := (Nat.ceil_lt_add_one (by positivity)).le
         _ ≤ _ := by linarith only [hDδ]
  let j := ⌊c*D⌋₊
  have hj₁ : (j : ℝ) ≤ c*D := Nat.floor_le (by positivity)
  have hj₂ : (j : ℝ) ≤ δ/8*D := hj₁.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hD0.le)
  have hdD : δ/8*D ≤ D := mul_le_of_le_one_left hD0.le (by linarith only [hδ1])
  have hk := hk₂.trans hdD
  have hj := hj₂.trans hdD
  have ha' : ‖(a : ℤ)‖ ≤ 4*D := by simpa using ha₂
  have hj' : ‖(j : ℤ)‖ ≤ 4*D := by simp; linarith only [hj, hD0]
  have hj0 : bump j j 0 = 1 := by simp [bump_at_zero]
  refine ⟨bump a k * bump j j, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Pi.mul_apply, hj0, mul_one, bump_at_zero]
    exact pow_ne_zero _ (by exact_mod_cast (Nat.choose_pos (show k ≤ a by rify; linarith only [hk, ha₁, hD0])).ne')
  · exact ((degree_bump _ _).mul (degree_bump _ _)).mono (by linarith only [hk₂, hj₂, hDδ])
  · intro z hz
    rw [Pi.mul_apply, norm_mul]
    refine (mul_le_mul (bump_bound _ _ _ zero_lt_one ha' hk hz)
      (bump_bound _ _ _ zero_lt_one hj' hj hz) (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hk, hj]
  · intro z hz hne
    have hz' : ‖z‖ ≤ j := by
      have : z.natAbs ≤ j := Nat.le_floor (by simpa [Int.norm_eq_abs] using hz)
      simpa [Int.norm_eq_abs] using (Nat.cast_le (α := ℝ)).mpr this
    rw [Pi.mul_apply, bump_kill j z hz' hne, mul_zero]
  · intro z hz hzα
    have hzs : s * ((a : ℤ) : ℝ) ≤ ‖z‖ := by
      push_cast
      calc
        _ ≤ s * (4*D) := by gcongr
        _ = α*D := by dsimp [s]; ring
        _ ≤ _ := hzα
    rw [Pi.mul_apply, Pi.mul_apply, hj0, mul_one, norm_mul]
    refine (mul_le_mul (bump_decay hs.le (by push_cast; linarith only [hz, hk, ha₁]) hzs)
      (bump_bound _ _ _ ht hj' hj hz) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have kj : (j : ℝ) ≤ e*t/4*D :=
      hj₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le)
    have jcost : 2*(1/t)*j ≤ e*D/2 := by
      rw [show 2*(1/t)*j = (2*j)/t by ring, div_le_iff₀ ht]
      linarith only [kj]
    dsimp [t,e] at jcost ⊢
    linarith only [jcost, mul_le_mul_of_nonneg_right hk₁ (sq_nonneg s)]

end OAI.NumberTheory.Transcendence.CurvePeriods.Slab
