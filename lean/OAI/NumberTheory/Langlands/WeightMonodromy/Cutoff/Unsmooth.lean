module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Cutoff
public import OAI.NumberTheory.Langlands.PNT.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Power saving with sharp cutoff before sharp GRH estimates are available. This lemma
passes from smoothed sums with varying test to sharp via a cutoff of power-saving
width. The admissible tests need only allow `exp(o(T))` derivative growth (`T` is
log-time); we apply diagonalization.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Cutoff

open Real Set Filter PNT
open scoped ContDiff Topology

noncomputable section

variable {ι : Type} (S : Size ι) (w : ι → ℂ)

private def staircase (T h : ℝ) (i : ι) : ℂ :=
  step h (S.L i - T) • S.L i • w i

def packet (T h : ℝ) : ℂ :=
  ∑ i ∈ S.through (exp T), cutoff h (S.L i - T) • S.L i • w i

private lemma packet_eq (T h : ℝ) (hh : 0 < h) :
    packet S w T h =
      ∑ i ∈ S.through (exp T), staircase S w T h i
      - ∑ i ∈ S.through (exp (T-1)), staircase S w (T-1) h i := by
  have hle := S.through_mono (exp_le_exp.mpr (show T - 1 ≤ T by linarith))
  rw [Finset.sum_subset hle (f := staircase S w (T-1) h), ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [cutoff, sub_smul, staircase, staircase, sub_sub_eq_add_sub]
    ring_nf
  · intro i _ hi
    rw [S.mem_through, ← S.exp_L, exp_le_exp] at hi
    rw [staircase, step_zero hh (by linarith), zero_smul]

variable (hi : Function.Injective S.q)

include hi in
private lemma card_bound [DecidableEq ι] (T h : ℝ) (hh : 0 < h) :
    ((S.through (exp T) \ S.through (exp (T - h))).card : ℝ) ≤ exp T * h + 1 := by
  classical
  have hc : (S.through (exp T) \ S.through (exp (T - h))).card ≤
      (Finset.Ioc ⌊exp (T-h)⌋₊ ⌊exp T⌋₊).card := by
    refine Finset.card_le_card_of_injOn S.q ?_ hi.injOn
    intro i h
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ioc, S.mem_through] at *
    exact ⟨(Nat.floor_lt (exp_pos _).le).mpr (lt_of_not_ge h.2), Nat.le_floor h.1⟩
  rw [Nat.card_Ioc] at hc
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_sub (Nat.floor_mono (exp_le_exp.mpr (by linarith)))]
  have h₁ := Nat.floor_le (exp_pos T).le
  have h₂ := Nat.lt_floor_add_one (exp (T-h))
  have h₃ : exp T * (-h + 1) ≤ exp (T-h) := by
    rw [sub_eq_add_neg T, exp_add]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
  linarith

variable {B : ℝ} (hB : 0 < B) (hw : ∀ i, ‖w i‖ ≤ B)

include hi hB hw

private lemma stair_error (T h : ℝ) (hT : 0 ≤ T) (hh : 0 < h) :
    ‖S.theta w (exp T) - ∑ i ∈ S.through (exp T), staircase S w T h i‖ ≤
      (exp T * h + 1) * (T * B) := by
  classical
  let I := S.through (exp T) \ S.through (exp (T-h))
  rw [Size.theta, ← Finset.sum_sub_distrib, ← Finset.sum_subset
    (show I ⊆ S.through (exp T) from Finset.sdiff_subset)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (card_bound S hi T h hh) (by positivity))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine norm_sum_le_of_le _ fun i him => ?_
    have hl := S.mem_through.mp (Finset.sdiff_subset him)
    rw [← S.exp_L, exp_le_exp] at hl
    nth_rw 1 [← one_smul ℝ (S.L i • w i)]
    rw [staircase, ← sub_smul, norm_smul, norm_smul,
      norm_of_nonneg (sub_nonneg.mpr (step_le ..)), norm_of_nonneg (S.L_pos _).le]
    apply le_trans (mul_le_of_le_one_left _ (sub_le_self _ (step_nonneg ..)))
    · gcongr
      exact hw i
    · exact mul_nonneg (S.L_pos _).le (norm_nonneg _)
  · intro i him hI
    unfold I at hI
    rw [Finset.mem_sdiff, and_iff_right him, not_not, S.mem_through,
      ← S.exp_L, exp_le_exp] at hI
    rw [staircase, step_one hh (by linarith), one_smul, sub_self]

private lemma packet_error (T h : ℝ) (hT : 1 ≤ T) (hh : 0 < h) :
    ‖S.theta w (exp T) - S.theta w (exp (T-1))‖ ≤
      2 * ((exp T * h + 1) * (T * B)) + ‖packet S w T h‖ := by
  refine (norm_le_norm_sub_add _ (packet S w T h)).trans ?_
  apply add_le_add_left
  rw [packet_eq _ _ _ _ hh, sub_sub_sub_comm, two_mul]
  refine (norm_sub_le ..).trans (add_le_add
    (stair_error S w hi hB hw T h (by linarith) hh)
    ((stair_error S w hi hB hw _ h (by linarith) hh).trans ?_))
  have : 0 ≤ T - 1 := by linarith
  have : 0 ≤ T := by linarith
  gcongr <;> linarith

private lemma delta_bound {d : ℝ} (hd : d ∈ Ioc 0 1)
    (H : ∀ a : ℝ → ℝ, (∀ T, 0 ≤ a T) → Tendsto a atTop (𝓝 0) →
      ∀ᶠ T in atTop, ‖packet S w T (width (a T) T)‖ ≤ exp ((1-d) * T)) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∃ K > 0, ∀ᶠ T in atTop,
      ‖S.theta w (exp T) - S.theta w (exp (T-1))‖ ≤ K * exp (b * T) := by
  obtain ⟨a, ⟨ha, had⟩, h⟩ := uniformize
    (P := fun T x => ‖packet S w T (width x T)‖ ≤ exp ((1-d) * T)) H hd.1
  have ha' := had.trans hd.2
  refine ⟨1-a/2, ⟨by linarith, by linarith⟩, 4 * B / (a/2) + 1, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with T h ht
  have ht' : 0 ≤ T := by linarith
  refine (packet_error S w hi hB hw T _ ht (width_mem ha.le T).1).trans ?_
  rw [add_mul (4 * B / _) 1, one_mul]
  refine add_le_add ?_ (h.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) ht')))
  rw [width, max_eq_left ht', ← exp_add]
  have h₁ : 1 ≤ exp (T + -(a*T)) := one_le_exp_iff.mpr (by nlinarith)
  have h₂ : T ≤ exp (a/2 * T) / (a/2) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; linarith [add_one_le_exp (a/2*T)])
  apply le_trans (b := 2 * ((exp (T + -(a*T)) + exp (T + -(a*T))) *
    ((exp (a/2*T) / (a/2)) * B)))
  · gcongr
  rw [show (1-a/2)*T = (T + -(a*T)) + a/2*T by ring, exp_add (T + -(a*T))]
  exact le_of_eq (by ring)

omit hi hB hw in
private lemma of_delta {b K : ℝ} (hb : 0 < b) (hK : 0 < K)
    (h : ∀ᶠ T in atTop, ‖S.theta w (exp T) - S.theta w (exp (T-1))‖ ≤ K * exp (b * T)) :
    ∃ C > 0, ∀ T : ℝ, 0 ≤ T → ‖S.theta w (exp T)‖ ≤ C * exp (b * T) := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  have u := (hU U le_rfl).2
  let M := ∑ i ∈ S.through (exp U), ‖S.L i • w i‖
  have p : 0 < 1 - exp (-b) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  let C := max M (K / (1 - exp (-b)))
  have c : 0 < C := (div_pos hK p).trans_le (le_max_right ..)
  have small (T : ℝ) (ht : 0 ≤ T) (ht' : T ≤ U) :
      ‖S.theta w (exp T)‖ ≤ C * exp (b*T) := by
    refine le_trans ?_ (le_mul_of_one_le_right c.le (one_le_exp_iff.mpr (by positivity)))
    refine (norm_sum_le ..).trans (le_trans ?_ (le_max_left ..))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (S.through_mono (exp_le_exp.mpr ht')) (fun _ _ _ => norm_nonneg _)
  refine ⟨C,c,fun T ht => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt T
  induction n generalizing T with
  | zero => simp at hn; linarith
  | succ n ih =>
    rcases le_total T U with hu|hu
    · exact small T ht hu
    refine (norm_le_norm_sub_add ..).trans
      ((add_le_add (hU T hu).1 (ih (T-1) (by linarith) (by push_cast at hn; linarith))).trans ?_)
    rw [show b * (T-1) = -b + b*T by ring, exp_add, ← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have : K ≤ C * (1 - exp (-b)) := (div_le_iff₀ p).mp (le_max_right ..)
    linarith

lemma unsmooth {d : ℝ} (hd : d ∈ Ioc 0 1)
    (H : ∀ a : ℝ → ℝ, (∀ T, 0 ≤ a T) → Tendsto a atTop (𝓝 0) →
      ∀ᶠ T in atTop, ‖packet S w T (width (a T) T)‖ ≤ exp ((1-d) * T)) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ X : ℝ, 1 ≤ X → ‖S.theta w X‖ ≤ C * X ^ b := by
  obtain ⟨b,hb,K,hK,h⟩ := delta_bound S w hi hB hw hd H
  obtain ⟨C,hC,h⟩ := of_delta S w hb.1 hK h
  refine ⟨b,hb,C,hC,fun X hX => ?_⟩
  have p : 0 < X := by linarith
  rw [Real.rpow_def_of_pos p, mul_comm _ b]
  simpa [exp_log p] using h (log X) (log_nonneg hX)

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Cutoff
