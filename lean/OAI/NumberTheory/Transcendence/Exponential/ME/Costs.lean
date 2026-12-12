module

public import OAI.NumberTheory.Transcendence.Exponential.ME.HighJet
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Parameter budgeting

A convenient common allowance for each jet-height cost is
exp(Z²(k+l)), for jet order l and Z the slow parameter p.1.

Here `DenOK` records that for certain inputs the jet denominator is
bounded by this allowance. We'll deduce propagation when this is
available; its proof is separate.

We also check that even after multiplying logarithmic costs by the
size of our Galois orbit, the smallness achieved via Cauchy is
strong enough.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Real Filter PowerSeries

def cost (p : Param) (l : ℕ) : ℝ :=
  (p.1 : ℝ)^2 * ((p.k : ℝ)+l)

lemma cost_nonneg (p : Param) (l : ℕ) : 0 ≤ cost p l := by unfold cost; positivity

def DenOK (m : ℕ) (p : Param) : Prop :=
  ∀ (F : FrameState), F.Clears m → ∀ (Q : p.ArrayCoeff) (r l : ℕ),
    ∃ d : ℕ, 0 < d ∧ d ≤ exp (cost p l) ∧ IsIntegral ℤ (d * coeff l (F.testSeries Q r))

lemma slow : Tendsto (fun p : Param => p.1) large atTop :=
  tendsto_fst.mono_left curry_le_prod

lemma depth_large : Tendsto Param.depth large atTop :=
  (tendsto_pow_atTop (by decide : 40 ≠ 0)).comp slow

lemma log_large (a b : ℝ) :
    ∀ᶠ p : Param in large, a + b * log p.1 ≤ p.1 := by
  have h0 : Tendsto (fun p : Param => (p.1 : ℝ)) large atTop :=
    tendsto_natCast_atTop_atTop.comp slow
  filter_upwards [h0.eventually ((isLittleO_log_id_atTop.const_mul_left b).bound
    (by norm_num : (0:ℝ) < 1/2)), h0.eventually (eventually_ge_atTop (2*a))]
    with p hp ha
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg (by positivity), abs_le] at hp
  linarith

lemma eventual_shape : ∀ᶠ p : Param in large, 2 ≤ p.1 ∧ p.d ≤ p.k ∧ 0 < p.k := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with Z hZ
  filter_upwards [eventually_ge_atTop (Z^53), eventually_ge_atTop 1] with t ht h1
  change 2 ≤ Z ∧ Z^53 ≤ t*2^t ∧ 0 < t*2^t
  exact ⟨hZ, ht.trans (Nat.le_mul_of_pos_right _ (by positivity)),
    Nat.mul_pos h1 (by positivity)⟩

lemma log_window {p : Param} (hp : 2 ≤ p.1) {n : ℕ} (hn : 0 < n) (hu : n ≤ 2*p.depth) :
    log n ≤ 41 * log p.1 := by
  have ht : n ≤ p.1^41 := hu.trans (by
    rw [Param.depth, pow_succ' _ 40]; gcongr)
  have h := Real.log_le_log (by positivity)
    (show (n : ℝ) ≤ (p.1 : ℝ)^41 by exact_mod_cast ht)
  rwa [Real.log_pow, Nat.cast_ofNat] at h

lemma eventual_arch : ∀ᶠ p : Param in large,
    ∀ n : ℕ, 0 < n → n ≤ 2*p.depth → ∀ l : ℕ,
      sizeBound n ^ (4*l + 22*(p.k+p.d)) ≤ exp (cost p l) := by
  filter_upwards [eventual_shape, log_large 0 (44 * 29 * 41)]
    with p hp hlog n hn hu l
  have ht := log_window hp.1 hn hu
  have hw : 4*l + 22*(p.k+p.d) ≤ 44*(p.k+l) := by omega
  rw [sizeBound, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow,
    Real.log_pow, Nat.cast_ofNat]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
  calc
    _ ≤ (44 * (p.k + (l:ℝ))) * (29 * log n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
        (mul_nonneg (by norm_num) (Real.log_nonneg h1))
    _ = 44 * (29 * log n) * (p.k + (l:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

lemma hecke_count {n : ℕ} (hn : 0 < n) :
    (Fintype.card (Hecke n) : ℝ) ≤ n * (1 + log n) := by
  rw [Hecke.card, Nat.cast_sum, ← Nat.sum_div_divisors n (fun d => (d : ℝ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity))
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  push_cast
  calc
    _ = ∑ d ∈ n.divisors, (n : ℝ) * (d : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Nat.cast_div (Nat.mem_divisors.mp hd).1
        (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'), div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd => Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1⟩)
      (fun _ _ _ => by positivity)

lemma eventual_count (R : ℕ) :
    ∀ᶠ p : Param in large, ∀ n : ℕ, 0 < n → n ≤ 2*p.depth →
      R * Fintype.card (Hecke n) ≤ p.1 * p.depth := by
  filter_upwards [eventual_shape, log_large (R*2) (R*2*41)]
    with p hp hlog n hn hu
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (Fintype.card (Hecke n) : ℝ) ≤ 2*p.depth * (1 + 41 * log p.1) :=
    (hecke_count hn).trans (mul_le_mul (by exact_mod_cast hu)
      (by linarith [log_window hp.1 hn hu])
      (by linarith [Real.log_nonneg h1]) (by positivity))
  have : (R : ℝ) * Fintype.card (Hecke n) ≤ (p.1 : ℝ) * p.depth :=
    (mul_le_mul_of_nonneg_left h (by positivity)).trans (by
      convert! mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg' (α := ℝ) p.depth) using 1
      ring)
  exact_mod_cast this

private lemma budget_aux {R Z Y k e l : ℕ} (he : 0 < e) (hl : e*l < k*Y)
    (hz : 6*(R+1) ≤ Z) (hc : 6*(R+1)*e ≤ Z*Y) :
    (1+R*e)*3*(k+l) < Z*Y*k := by
  refine lt_of_mul_lt_mul_left (a := 2) ?_ (by decide)
  calc
    _ = 6 * (1+R*e) * (k+l) := by ring
    _ ≤ 6 * (e+R*e) * (k+l) := by gcongr; exact he
    _ = 6*(R+1)*e * k + 6*(R+1)*(e*l) := by ring
    _ < Z*Y*k + Z*(k*Y) :=
      add_lt_add_of_le_of_lt (by gcongr)
        ((Nat.mul_lt_mul_of_pos_left hl (by positivity)).trans_le (by gcongr))
    _ = _ := by ring

lemma eventual_budget (R : ℕ) :
    ∀ᶠ p : Param in large, ∀ n : ℕ, 0 < n → n ≤ 2*p.depth →
      ∀ e : ℕ, 0 < e → e ≤ Fintype.card (Hecke n) →
        ∀ l, e*l < p.k*p.depth →
          (1+R*(e:ℝ)) * (3 * cost p l) < (p.1:ℝ)^43 * p.k := by
  filter_upwards [slow.eventually (eventually_ge_atTop (6*(R+1))),
    eventual_count (6*(R+1))] with p hz hc n hn hu e he he' l hl
  have aux := budget_aux he hl hz
    ((Nat.mul_le_mul_left _ he').trans (hc n hn hu))
  have hz' : 0 < p.1 := by omega
  have ha : (1+R*(e:ℝ))*3*(p.k+(l:ℝ)) < p.1 * (p.1:ℝ)^40 * p.k := by
    unfold Param.depth at aux
    exact_mod_cast aux
  unfold cost
  convert! mul_lt_mul_of_pos_left ha (pow_pos (by exact_mod_cast hz' : (0:ℝ) < p.1) 2)
    using 1 <;> ring

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
