module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Galois
public import OAI.NumberTheory.Transcendence.Schanuel.Places.Height

/-! # Local bounds, truncated series at a place -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

universe u

open Curves PowerSeries Places Real

variable {L : Line ℚ} {A : Cover L} {Z : Type u}
variable {v : Place} {b c h : ℝ} {M : ℕ}

def Safe (v : Place) (M : ℕ) (b : ℝ) (f : ℂ⟦X⟧) : Prop :=
  ∀ n ≤ M, v.abv (coeff n f) ≤ exp b

lemma log_nat (n : ℕ) : log n ≤ (n : ℝ) := by
  obtain rfl|hn := n.eq_zero_or_pos
  · simp
  · linarith [log_le_sub_one_of_pos (show (0:ℝ) < n by positivity)]

lemma log_succ (n : ℕ) : log ((n:ℝ)+1) ≤ n := by
  linarith [log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)]

namespace Safe
variable {f g : ℂ⟦X⟧}

lemma mono (hf : Safe v M b f) (le : b ≤ c) : Safe v M c f :=
  fun n hn => (hf n hn).trans (exp_le_exp.mpr le)

lemma zero : Safe v M b 0 := fun n _ => by rw [map_zero, map_zero]; positivity

lemma neg (hf : Safe v M b f) : Safe v M b (-f) :=
  fun n hn => by rw [map_neg, AbsoluteValue.map_neg]; exact hf n hn

lemma add (hf : Safe v M b f) (hg : Safe v M b g) :
    Safe v M (b+v.a) (f+g) := by
  intro n hn
  rw [map_add]
  refine (v.add_le (hf n hn) (hg n hn)).trans ?_
  have h : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h v.a_nonneg]

lemma sub (hf : Safe v M b f) (hg : Safe v M b g) :
    Safe v M (b+v.a) (f-g) := sub_eq_add_neg f g ▸ hf.add hg.neg

lemma mul_X (hf : Safe v M b f) : Safe v M b (f*X) := by
  intro n hn
  cases n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff, exp_nonneg]
  | succ n =>
    rw [coeff_succ_mul_X]
    exact hf n (by omega)

lemma mul_C (hf : Safe v M b f) {z : ℂ} (hz : v.abv z ≤ exp h) :
    Safe v M (b+h) (f*C z) :=
  fun n hn => by rw [coeff_mul_C]; exact v.mul_le (hf n hn) hz

lemma mul_path (hf : Safe v M b f) {P : Vertex A Z}
    (hz : v.abv P.z ≤ exp h) (hs : v.abv P.slope ≤ exp h) :
    Safe v M (b+h+v.a) (f * taylorSeries 0 P.path) := by
  rw [series_path, mul_add, ← mul_assoc]
  exact (hf.mul_C hz).add (hf.mul_X.mul_C hs)

lemma sum {ι : Type*} {s : Finset ι} {F : ι → ℂ⟦X⟧}
    (h : ∀ i ∈ s, Safe v M b (F i)) :
    Safe v M (v.a*s.card + b) (∑ i ∈ s, F i) := by
  intro n hn
  rw [map_sum]
  refine (v.sum_le (fun i hi => h i hi n hn)).trans ?_
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (log_nat s.card) v.a_nonneg]

lemma mul (hf : Safe v M b f) (hg : Safe v M c g) :
    Safe v M (v.a*M + (b+c)) (f*g) := by
  intro n hn
  rw [coeff_mul]
  refine (v.sum_le (r := b+c) (fun i hi => ?_)).trans ?_
  · have : i.1+i.2=n := by simpa using hi
    exact v.mul_le (hf i.1 (by omega)) (hg i.2 (by omega))
  · rw [exp_le_exp, Finset.Nat.card_antidiagonal]
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((log_succ _).trans (by exact_mod_cast hn)) v.a_nonneg) le_rfl

end Safe

lemma choose_le (v : Place) (n k : ℕ) :
    v.abv (n.choose k) ≤ exp (n*v.a) := by
  by_cases e : n.choose k = 0
  · simp [e,exp_nonneg]
  have h := v.int_le (n.choose k)
  push_cast at h
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at h
  refine h.trans ?_
  have c : (n.choose k : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n k
  rw [exp_le_exp, mul_comm _ v.a]
  refine mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (by positivity)).mpr ?_) v.a_nonneg
  rw [← mul_one (n : ℝ), exp_nat_mul]
  exact c.trans (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _)

lemma power_le {x : ℂ} (hx : v.abv x ≤ exp h) (n : ℕ) :
    v.abv (x^n) ≤ exp (n*h) := by
  rw [map_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (AbsoluteValue.nonneg ..) hx _

lemma lift_t (P : Vertex A Z) (x : P.Sheets) :
    lift P.toPoint x P.path 0 A.t = taylorSeries 0 P.path := by
  apply taylorSeries_congr
  have h : P.path 0 ∈ Base L := P.path_zero.symm ▸ P.base.property
  exact ((P.path_analytic 0).continuousAt.eventually ((isOpen_U _).eventually_mem h)).mono
    fun z hz => A.z_directSection x hz

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
