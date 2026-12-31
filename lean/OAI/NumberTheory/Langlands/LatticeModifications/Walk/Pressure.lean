module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.API
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pressure

Linear measurements of activity to aggregate the demands from
many scales on each leaf.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk
open Node Finset

def ramp (h r : ℕ) : ℝ := min 1 ((r+1:ℝ)/h)

def window (m a b r : ℕ) : ℝ := ramp (radius m a) r - ramp (radius m b) r

def pressure (N m a b : ℕ) (v : Node → ℝ) : ℝ :=
  ∑ r ∈ range N, window m a b r * ave r v

variable (N m a b r : ℕ)

lemma radius_pos : 0 < radius m a := pow_pos (by decide) _
lemma radius_mono : Monotone (radius m) :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) (by gcongr)

lemma radius_succ : radius m (a+1) = 2*blockEnd m a := by
  unfold blockEnd radius
  rw [show (m+2)*(a+1)+1 = ((m+2)*a+1)+m+2 by ring, pow_add, pow_add]; ring

lemma blockEnd_eq : blockEnd m b = 2^((m+2)*(b+1)) := by
  have e := radius_succ m b
  unfold radius at e
  rw [pow_succ, Nat.mul_comm] at e
  omega

lemma blockEnd_ge : 2 * radius m b ≤ blockEnd m b :=
  Nat.le_mul_of_pos_right _ (by positivity)

lemma blockEnd_le {m p b : ℕ} (hb : b < m^4*2^p) : blockEnd m b ≤ 2^spanN m p := by
  rw [blockEnd_eq, spanN, mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hb)

lemma ramp_nonneg : 0 ≤ ramp b r := by unfold ramp; positivity
lemma ramp_one {b r} (hb : 0 < b) (h : b ≤ r+1) : ramp b r = 1 :=
  min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast h))

lemma ramp_anti {a b} (ha : 0 < a) (hab : a ≤ b) : ramp b r ≤ ramp a r := by
  unfold ramp; gcongr

lemma window_nonneg {a b} (h : a ≤ b) : 0 ≤ window m a b r :=
  sub_nonneg.mpr (ramp_anti r (radius_pos m a) (radius_mono m h))

lemma window_le : window m a b r ≤ 1 :=
  (sub_le_self _ (ramp_nonneg _ _)).trans (min_le_left ..)

lemma window_ge {r} (h : r < blockEnd m a) :
    ramp (radius m a) r ≤ 2 * window m a (a+1) r := by
  unfold window
  rw [radius_succ]
  have hp := radius_pos m a
  have hp' : 0 < blockEnd m a := by omega
  have e : 2 * ramp (2 * blockEnd m a) r ≤ ramp (radius m a) r := by
    calc
      _ ≤ 2 * ((r+1:ℝ) / (↑(2*blockEnd m a):ℝ)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = (r+1:ℝ) / (blockEnd m a : ℝ) := by push_cast; ring
      _ ≤ _ := by
        refine le_min ((div_le_one (by positivity)).mpr (by exact_mod_cast h)) ?_
        gcongr
        have := blockEnd_ge m a
        omega
  linarith

private lemma ramp_sum {a} (ha : 0 < a) :
    ∑ r ∈ range N, (ramp a r - ramp (a*2) r) / (r+1:ℝ) ≤ 2 := by
  refine le_trans ?_ (min_le_right (N / (a : ℝ)) 2)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    by_cases h : a*2 ≤ N+1
    · rw [ramp_one ha (by omega), ramp_one (by positivity) h, sub_self, zero_div, add_zero]
      exact ih.trans (by gcongr; omega)
    rw [min_eq_left]
    · have e : (ramp a N - ramp (a*2) N) / (N+1:ℝ) ≤ 1 / (a:ℝ) := by
        rw [div_le_iff₀ (by positivity), show 1/(a:ℝ)*(N+1)=(N+1:ℝ)/(a:ℝ) by ring]
        exact (sub_le_self _ (ramp_nonneg _ _)).trans (min_le_right ..)
      rw [Nat.cast_succ, add_div]
      exact add_le_add (ih.trans (min_le_left ..)) e
    · rw [div_le_iff₀ (by positivity)]
      exact_mod_cast show N+1 ≤ 2*a by omega

lemma ramp_diff_sum {a b : ℕ} (h : a ≤ b) :
    ∑ r ∈ range N, (ramp (2^a) r - ramp (2^b) r) / (r+1:ℝ) ≤ 2 * ((b:ℝ)-a) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    have e := add_le_add ih (ramp_sum N (a:=2^b) (by positivity))
    rw [← sum_add_distrib] at e
    rw [Nat.cast_succ, pow_succ]
    apply le_trans _ (e.trans_eq (by ring))
    exact sum_le_sum fun r _ => le_of_eq (by ring)

lemma harmonic_sum_bound :
    ∑ r ∈ range (2^N), 1 / (r+1:ℝ) ≤ 2 * N + 1 := by
  have e := ramp_diff_sum (2^N) (Nat.zero_le N)
  simp only [pow_zero, Nat.cast_zero, sub_zero] at e
  have ee : ∑ _ ∈ range (2^N), 1 / (2:ℝ)^N = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    field_simp
  apply le_trans _ (add_le_add e ee.le)
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [ramp_one (by decide) (by omega), sub_div]
  have h : ramp (2 ^ N) r / (r + 1:ℝ) ≤ 1 / (2:ℝ)^N := by
    rw [div_le_iff₀ (by positivity)]
    apply le_trans (min_le_right ..)
    push_cast
    exact le_of_eq (by ring)
  linarith

variable (c : ℕ) (v u : Node → ℝ)

@[simp] lemma pressure_self : pressure N m a a v = 0 := by simp [pressure, window]

lemma pressure_add :
    pressure N m a b v + pressure N m b c v = pressure N m a c v := by
  unfold pressure
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold window; ring

lemma pressure_sub :
    pressure N m a b (fun w => v w - u w) = pressure N m a b v - pressure N m a b u := by
  simp only [pressure, ave_sub, mul_sub, sum_sub_distrib]

lemma pressure_mono {N N' a b} (hn : N ≤ N') (h : a ≤ b) (hv : ∀ w, 0 ≤ v w) :
    pressure N m a b v ≤ pressure N' m a b v :=
  sum_le_sum_of_subset_of_nonneg (range_mono hn)
    fun _ _ _ => mul_nonneg (window_nonneg _ _ h) (le_ave _ fun w _ => hv w)

lemma pressure_div (d : ℝ) :
    pressure N m a b (fun w => v w / d) = pressure N m a b v / d := by
  induction N with
  | zero => simp [pressure]
  | succ N ih =>
    unfold pressure at *
    rw [sum_range_succ, sum_range_succ, ih, ave_div]
    ring

lemma pressure_sq {a b : ℕ} (h : a ≤ b) :
    (pressure N m a b v)^2 ≤ energy N v * (2 * (m+2:ℝ) * ((b:ℝ)-a)) := by
  rcases h.eq_or_lt with rfl | ht
  · simp
  set W := 2 * (m+2:ℝ) * ((b:ℝ)-a)
  set P := pressure N m a b v
  have hW : 0 < W := mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast ht))
  have hsum : ∑ r ∈ range N, window m a b r / (r+1:ℝ) ≤ W := by
    unfold window radius
    apply le_trans (ramp_diff_sum _ (by gcongr))
    unfold W
    push_cast
    exact le_of_eq (by ring)
  have e (δ : ℝ) : 2 * δ * P ≤ energy N v + δ^2 * W := by
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (sq_nonneg δ)))
    unfold P pressure energy
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    set z := window m a b r
    have hz : z ^ 2 ≤ z := by
      nlinarith [show 0 ≤ z from window_nonneg _ _ h, show z ≤ 1 from window_le ..]
    rw [← mul_assoc, ← ave_mul, ← ave_mul, ← ave_const r (δ^2 * _), ← ave_add]
    refine ave_mono _ fun w _ => ?_
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg ((r+1:ℝ)*v w - δ*z), mul_le_mul_of_nonneg_left hz (sq_nonneg δ)]
  specialize e (P / W)
  field_simp at e
  nlinarith

end OAI.NumberTheory.Langlands.LatticeModifications.Walk
