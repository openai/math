module

import OAI.ArithmeticGeometry.Langlands.Packing

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Extract
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Ratio
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Script

/-!
# Choosing word depths

One-word natural length at stage n is about exp(n).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands

open Filter NumberField Real

variable {G E K L ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Fintype ι]

variable {S : Script G E}

namespace Dial

variable (c : Codec E K)

def atSlope (s : ℝ) (n : ℕ) : ℕ := ⌈s * n / log c.base⌉₊

private theorem logpos : 0 < log c.base := log_pos c.one_lt_base

variable {s : ℝ}

theorem log_le (s : ℝ) (n : ℕ) : s * n ≤ atSlope c s n * log c.base :=
  (div_le_iff₀ (logpos c)).mp (Nat.le_ceil _)

theorem lower (s : ℝ) (n : ℕ) : exp (s*n) ≤ c.base ^ atSlope c s n := by
  rw [← exp_log (pow_pos c.base_pos _), exp_le_exp, log_pow]
  exact log_le ..

theorem upper (hs : 0 < s) (n) : c.base ^ atSlope c s n ≤ exp (s*n) * c.base := by
  apply (log_le_log_iff (pow_pos c.base_pos _) (mul_pos (exp_pos _) c.base_pos)).mp
  rw [log_pow, log_mul (exp_pos _).ne' c.base_pos.ne', log_exp,
    ← le_div_iff₀ (logpos c), add_div, div_self (logpos c).ne']
  have := logpos c
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem eventually_ge (hs : 0 < s) (k : ℕ) :
    ∀ᶠ n in atTop, k ≤ atSlope c s n := by
  filter_upwards [eventually_ge_atTop ⌈k * log c.base / s⌉₊] with n hn
  suffices (k:ℝ) ≤ atSlope c s n by exact_mod_cast this
  refine le_of_mul_le_mul_right ?_ (logpos c)
  exact le_trans ((div_le_iff₀' hs).mp (Nat.ceil_le.mp hn)) (log_le ..)

theorem linear (s) : ∃ C : ℕ, ∀ n, atSlope c s n ≤ C * n := by
  refine ⟨⌈s / log c.base⌉₊, fun n ↦ Nat.ceil_le.mpr ?_⟩
  rw [Nat.cast_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

def clock : Ratio.Clock c where
  t := atSlope c 1
  mono := by
    intro m n le
    apply Nat.ceil_mono
    simp only [one_mul]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) (logpos c).le
  space n x eq lt := by
    by_contra ne
    apply lt.not_ge
    exact le_trans (by simpa using lower c 1 n) (c.spacing eq ne)

theorem lower_clock (n : ℕ) : exp n ≤ c.base ^ (clock c).t n := by
  simpa [clock] using lower c 1 n

theorem upper_clock (n : ℕ) : c.base ^ (clock c).t n ≤ exp n * c.base := by
  simpa [clock] using upper c zero_lt_one n

variable (d : Codec E L)

theorem apart (ne : ∃ x, ‖c.emb x‖ ≠ ‖d.emb x‖) :
    Ratio.Apart (clock c) (clock d) := by
  intro n x eq eq' lt
  by_contra nz
  exact lt.not_ge ((mul_le_mul (lower_clock c n) (lower_clock d n)
    (exp_pos _).le (pow_nonneg c.base_pos.le _)).trans (c.spacing_prod d ne eq eq' nz))

theorem pair : ∃ C : ℕ, ∀ n,
    (clock c).t n ≤ C * n ∧ (clock d).t n ≤ C * n ∧ n ≤ C * (clock c).t n ∧
      c.base ^ (clock c).t n ≤ C * d.base ^ (clock d).t n ∧
      d.base ^ (clock d).t n ≤ C * c.base ^ (clock c).t n := by
  obtain ⟨a,ha⟩ := linear c 1
  obtain ⟨b,hb⟩ := linear d 1
  let C := a + b + ⌈log c.base⌉₊ + ⌈c.base⌉₊ + ⌈d.base⌉₊
  refine ⟨C, fun n ↦ ⟨(ha n).trans (Nat.mul_le_mul_right _ (by omega)),
    (hb n).trans (Nat.mul_le_mul_right _ (by omega)), ?_, ?_, ?_⟩⟩
  · have h : (n : ℝ) ≤ C * ((clock c).t n : ℝ) := by
      simpa [clock] using (log_le c 1 n).trans (show _ ≤ C * (atSlope c 1 n : ℝ) by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Nat.ceil_le.mp (by omega)) (by positivity))
    exact_mod_cast h
  · refine (upper_clock ..).trans ?_
    rw [mul_comm]
    exact mul_le_mul (Nat.ceil_le.mp (by omega)) (lower_clock ..) (exp_pos _).le
      (by positivity)
  · refine (upper_clock ..).trans ?_
    rw [mul_comm]
    exact mul_le_mul (Nat.ceil_le.mp (by omega)) (lower_clock ..) (exp_pos _).le
      (by positivity)

theorem tiny : Ratio.Tiny (fun n ↦ c.base ^ (clock c).t n * slim n) := by
  intro C
  filter_upwards [eventually_ge_atTop ⌈|C| * c.base⌉₊] with n hn
  rw [slim, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  refine (mul_le_mul (le_abs_self C) (upper_clock c n)
    (pow_nonneg c.base_pos.le _) (abs_nonneg _)).trans_lt ?_
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left ((Nat.ceil_le.mp hn).trans_lt (by simp)) (exp_pos _)

/-- The entropy gain in a single coordinate dominates the visible loss. -/
theorem beats (hs : 0 < s) (j : ℕ) :
    ∀ᶠ n in atTop, j ≤ atSlope c s n ∧
      (s/2) * n < log (Nat.card (Word K (atSlope c s n - j))) := by
  filter_upwards [eventually_ge c hs j,
    eventually_gt_atTop ⌈(j * log c.base) / (s/2)⌉₊] with n le hn
  refine ⟨le,?_⟩
  have gt : j * log c.base < s / 2 * n :=
    (div_lt_iff₀' (by positivity)).mp
      ((Nat.le_ceil _).trans_lt (by exact_mod_cast hn))
  have dim : (1 : ℝ) ≤ Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  rw [c.card, log_pow, log_pow, Nat.cast_sub le]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right dim ?_)
  · linarith only [log_le c s n, gt]
  · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast le)) (logpos c).le

end Dial

theorem Visible.dense [Nonempty ι] {R : Type} [CommRing R] {t : ℕ}
    {pref : R →+* Word K t} {B : Set (ι → R)} {δ}
    (vis : Visible pref δ B)
    {s} (le : s ≤ t) (beats : δ < log (Nat.card (Word K s))) :
    Nat.card (ι → Word K t) <
      ((fun x ↦ pref ∘ x) '' B).ncard * Nat.card (Word K s) := by
  let a := ((fun x ↦ pref ∘ x) '' B).ncard
  have pos : 0 < (Nat.card (Word K s) : ℝ) := by exact_mod_cast Nat.card_pos
  have pos' : 0 < (Nat.card (ι → Word K t) : ℝ) := by exact_mod_cast Nat.card_pos
  change _ ≤ log a + δ at vis
  have p : 0 < a := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z, Nat.cast_zero, log_zero, zero_add] at vis
    refine (vis.trans_lt beats).not_ge (log_le_log pos ?_)
    norm_cast
    refine Nat.card_le_card_of_surjective (fun f ↦ Word.reduce le (f (Classical.arbitrary _))) ?_
    intro x
    obtain ⟨y,hy⟩ := Word.reduce_surjective le x
    exact ⟨fun _ ↦ y,hy⟩
  have : (Nat.card (ι → Word K t) : ℝ) < a * Nat.card (Word K s) := by
    apply (log_lt_log_iff pos' (by positivity)).mp
    rw [log_mul (by positivity) pos.ne']
    exact vis.trans_lt (by gcongr)
  exact_mod_cast this

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
