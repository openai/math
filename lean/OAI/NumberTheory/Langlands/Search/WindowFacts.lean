module

public import OAI.NumberTheory.Langlands.Search.Window
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Cast.Field

/-!
# Window and band facts

Elementary parameter facts, estimates for the shift window, and its representation
on a finer mesh.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search

variable {g n : ℕ}

lemma B_pos' (n : ℕ) : 0 < (B n : ℝ) := Nat.cast_pos.mpr (B_pos n)
lemma N_pos' (n : ℕ) : 0 < (N n : ℝ) := Nat.cast_pos.mpr (N_pos n)
lemma T_pos' (g n : ℕ) : 0 < (T g n : ℝ) := Nat.cast_pos.mpr (T_pos g n)

/-! ### Powers of two -/

lemma n_lt_B (n : ℕ) : n < B n := by
  rw [B_eq]
  exact Nat.lt_two_pow_self

lemma B_dvd_N (n : ℕ) : B n ∣ N n := by
  calc
    _ = 2 ^ n := B_eq n
    _ ∣ 2 ^ B n := pow_dvd_pow _ (n_lt_B n).le
    _ = _ := (N_eq n).symm

lemma N_pow_dvd_T (g n : ℕ) {k : ℕ} (hk : k ≤ 100) : N n ^ k ∣ T g n := by
  rw [T_eq]
  exact pow_dvd_pow _ (by omega)

lemma B_pow_dvd_T (g n : ℕ) {k : ℕ} (hk : k ≤ 100) : B n ^ k ∣ T g n :=
  (pow_dvd_pow_of_dvd (B_dvd_N n) k).trans (N_pow_dvd_T g n hk)

lemma T_dyadic (g n : ℕ) : ∃ k : ℕ, T g n = 2 ^ k := by
  rw [T_eq, N_eq, ← pow_mul]
  exact ⟨_, rfl⟩

lemma T_pow_dyadic (g n r : ℕ) : ∃ k : ℕ, T g n ^ r = 2 ^ k := by
  obtain ⟨k, e⟩ := T_dyadic g n
  rw [e, ← pow_mul]
  exact ⟨_, rfl⟩

lemma copies_dyadic (g n : ℕ) (a) : ∃ k : ℕ, copies g n a = 2 ^ k := by
  obtain ⟨k, e⟩ := T_pow_dyadic g n 2
  unfold copies
  rw [e, N_eq]
  split
  · rw [← pow_mul, ← pow_add]
    exact ⟨_, rfl⟩
  · rw [← pow_add]
    exact ⟨_, rfl⟩

lemma Lab_card (g n : ℕ) (a) :
    Fintype.card (Lab g n a) = N n ^ 3 * copies g n a :=
  (Fintype.card_prod ..).trans (congrArg₂ _ (Fintype.card_fin _) (Fintype.card_fin _))

lemma Lab_dyadic (g n : ℕ) (a) : ∃ k : ℕ, Fintype.card (Lab g n a) = 2 ^ k := by
  obtain ⟨k, e⟩ := copies_dyadic g n a
  rw [Lab_card, e, N_eq, ← pow_mul, ← pow_add]
  exact ⟨_, rfl⟩

/-! ### Window geometry -/

lemma ticks_pos (g : ℕ) (hn : 1 < B n) : 0 < ticks g n :=
  mul_pos (mul_pos (Nat.sub_pos_of_lt hn) (pow_pos (B_pos _) _)) (pow_pos (T_pos ..) _)

lemma win_nonempty (g : ℕ) (hn : 2 < B n) : Nonempty (Win g n) :=
  ⟨⟨⟨0, Nat.sub_pos_of_lt hn⟩, ⟨0, ticks_pos g (by omega)⟩⟩⟩

lemma pitch_pos (g n : ℕ) : 0 < pitch g n :=
  one_div_pos.mpr (mul_pos (pow_pos (B_pos' _) _) (pow_pos (T_pos' ..) _))

lemma ticks_mul_pitch (g n : ℕ) :
    ticks g n * pitch g n = 1 / B n - 1 / (B n : ℝ) ^ 2 := by
  unfold ticks pitch
  have := B_pos' n
  have := T_pos' g n
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ _ from B_pos n)]
  push_cast
  field_simp

lemma win_card (g n : ℕ) :
    Fintype.card (Win g n) = (B n - 2) * ticks g n := by
  simp [Win, Bin, Tick]

lemma win_card_le (g n : ℕ) :
    Fintype.card (Win g n) ≤ B n ^ 8 * T g n ^ 2 := by
  rw [win_card, ticks]
  calc
    _ ≤ B n * (B n * B n ^ 6 * T g n ^ 2) := Nat.mul_le_mul (Nat.sub_le ..)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
    _ = _ := by ring

lemma win_card_mul_pitch (g : ℕ) (hn : 2 ≤ B n) :
    Fintype.card (Win g n) * pitch g n = (1 - 2 / B n) * (1 - 1 / (B n : ℝ)) := by
  rw [win_card, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_ofNat, mul_assoc, ticks_mul_pitch]
  have := B_pos' n
  field_simp

/-- First offset of a bin. -/
def binStart (i : Bin n) : ℝ := (i.val + 1 : ℝ) / B n

lemma one_div_le_binStart (i : Bin n) : 1 / B n ≤ binStart i :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (B_pos' _).le

lemma binStart_end (i : Bin n) :
    binStart i + 1 / B n ≤ 1 - 1 / B n := by
  rw [binStart, le_sub_iff_add_le, ← add_div, ← add_div, div_le_iff₀ (B_pos' _), one_mul]
  have := i.isLt
  exact_mod_cast (show i.val + 1 + 1 + 1 ≤ B n by omega)

lemma binStart_sep {i j : Bin n} (h : i < j) : binStart i + 1 / B n ≤ binStart j := by
  rw [binStart, ← add_div]
  exact div_le_div_of_nonneg_right (add_le_add_left
    (by exact_mod_cast (show i.val + 1 ≤ j.val from h)) _) (B_pos' _).le

lemma binStart_le_offset (s : Win g n) : binStart s.1 ≤ offset g n s :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (pitch_pos ..).le)

lemma offset_le_bin (s : Win g n) :
    offset g n s + pitch g n + 1 / (B n : ℝ) ^ 2 ≤ binStart s.1 + 1 / B n := by
  have h := mul_le_mul_of_nonneg_right
    (show (s.2.val : ℝ) + 1 ≤ ticks g n by
      exact_mod_cast (show s.2.val + 1 ≤ _ from s.2.isLt))
    (pitch_pos g n).le
  rw [ticks_mul_pitch, add_mul, one_mul, le_sub_iff_add_le] at h
  rw [offset, add_assoc (_ / _), add_assoc]
  exact add_le_add le_rfl h

lemma offset_pitch_le_bin (s : Win g n) :
    offset g n s + pitch g n ≤ binStart s.1 + 1 / B n :=
  (le_add_of_nonneg_right (by positivity)).trans (offset_le_bin s)

lemma offset_lower (s : Win g n) : 1 / B n ≤ offset g n s :=
  (one_div_le_binStart _).trans (binStart_le_offset s)

lemma offset_upper (s : Win g n) :
    offset g n s + pitch g n ≤ 1 - 1 / B n :=
  (offset_pitch_le_bin s).trans (binStart_end _)

lemma offset_pos (s : Win g n) : 0 < offset g n s :=
  (one_div_pos.mpr (B_pos' _)).trans_le (offset_lower s)

lemma offset_pitch_lt_one (s : Win g n) : offset g n s + pitch g n < 1 :=
  (offset_upper s).trans_lt (sub_lt_self _ (one_div_pos.mpr (B_pos' _)))

lemma offset_lt_one (s : Win g n) : offset g n s < 1 :=
  (lt_add_of_pos_right _ (pitch_pos ..)).trans (offset_pitch_lt_one s)

lemma offset_bin_gap {s t : Win g n} (h : s.1 < t.1) :
    offset g n s + pitch g n + 1 / (B n : ℝ) ^ 2 ≤ offset g n t :=
  (offset_le_bin s).trans ((binStart_sep h).trans (binStart_le_offset t))

lemma offset_tick_sep {s t : Win g n} (h : s.1 = t.1) (h' : s.2 < t.2) :
    offset g n s + pitch g n ≤ offset g n t := by
  unfold offset
  rw [h, add_assoc, ← add_one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show s.2.val + 1 ≤ t.2.val from h')) (pitch_pos ..).le)

lemma offset_sep {s t : Win g n} (h : s ≠ t) :
    offset g n s + pitch g n ≤ offset g n t ∨ offset g n t + pitch g n ≤ offset g n s := by
  rcases lt_trichotomy s.1 t.1 with e | e | e
  · exact .inl ((offset_pitch_le_bin s).trans ((binStart_sep e).trans (binStart_le_offset t)))
  · rcases lt_or_gt_of_ne (show s.2 ≠ t.2 from fun g => h (Prod.ext e g)) with g | g
    · exact .inl (offset_tick_sep e g)
    · exact .inr (offset_tick_sep e.symm g)
  · exact .inr ((offset_pitch_le_bin t).trans ((binStart_sep e).trans (binStart_le_offset s)))

@[simp] lemma overlap_self (s : Win g n) : overlap g n s s = 1 := by simp [overlap]

lemma overlap_comm (s t : Win g n) : overlap g n s t = overlap g n t s :=
  congrArg (1 - ·) (abs_sub_comm ..)

lemma overlap_pos (s t : Win g n) : 0 < overlap g n s t := by
  rw [overlap, sub_pos, abs_sub_lt_iff]
  exact ⟨(sub_lt_self _ (offset_pos t)).trans (offset_lt_one s),
    (sub_lt_self _ (offset_pos s)).trans (offset_lt_one t)⟩

lemma overlap_le_one (s t : Win g n) : overlap g n s t ≤ 1 :=
  sub_le_self _ (abs_nonneg _)

/-! ### Normalizations -/

lemma high_eq (p : Cfg g n) (hc : 0 < p.c) (z : ℝ) :
    high g n z = target g n z * (p.σ / p.Λ) := by
  have := p.σ_pos hc
  have := p.m_pos hc
  have := T_pos' g n
  calc
    _ = (p.σ ^ 2 / p.m) * (1 + z / (T g n : ℝ) ^ 2) := by
      rw [high, p.σ_sq hc]
      field_simp
    _ = _ := by
      rw [target, Cfg.Λ]
      field_simp

lemma high_strictMono (g n : ℕ) : StrictMono (high g n) := by
  have := T_pos' g n
  intro x y h
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (div_lt_div_of_pos_right h (by positivity)) _) (by positivity)

lemma target_strictMono (g n : ℕ) : StrictMono (target g n) :=
  fun _ _ h => add_lt_add_right (div_lt_div_of_pos_right h (T_pos' ..)) _

end OAI.NumberTheory.Langlands.Search

/-!
## Discrete scan bands

On `2*M` columns covering the normalized x range [-1,1], a scan window picks `M`
consecutive columns (`M` a multiple of the shift denominator).
-/

namespace OAI.NumberTheory.Langlands.Search

def strip (m a b : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => a ≤ i.val ∧ i.val < b

@[simp] lemma mem_strip {m a b : ℕ} {i : Fin m} :
    i ∈ strip m a b ↔ a ≤ i.val ∧ i.val < b := by simp [strip]

lemma strip_card {m a b : ℕ} (hb : b ≤ m) : (strip m a b).card = b - a := by
  have eq : (strip m a b).image Fin.val = Finset.Ico a b := by
    ext i
    rw [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h, rfl⟩
      exact mem_strip.mp h
    · exact fun h => ⟨⟨i, h.2.trans_le hb⟩, mem_strip.mpr h, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, eq, Nat.card_Ico]

def pitchDen (g n : ℕ) : ℕ := B n ^ 8 * T g n ^ 2

lemma pitchDen_pos (g n : ℕ) : 0 < pitchDen g n :=
  mul_pos (pow_pos (B_pos _) _) (pow_pos (T_pos ..) _)

variable {g n : ℕ}

def start (M : ℕ) (s : Win g n) : ℕ :=
  (s.1.val + 1) * (M / B n) + s.2.val * (M / pitchDen g n)

def band (M : ℕ) (s : Win g n) : Finset (Fin (2 * M)) :=
  strip (2 * M) (start M s) (start M s + M)

variable {M : ℕ}

lemma B_dvd_pitchDen (g n : ℕ) : B n ∣ pitchDen g n :=
  dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _

lemma start_cast (h : pitchDen g n ∣ M) (s : Win g n) :
    (start M s : ℝ) = offset g n s * M := by
  rw [start, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_div ((B_dvd_pitchDen g n).trans h) (B_pos' n).ne',
    Nat.cast_div h (Nat.cast_ne_zero.mpr (pitchDen_pos ..).ne'), offset, pitch, pitchDen]
  push_cast
  ring

lemma start_le (h : pitchDen g n ∣ M) (s : Win g n) : start M s ≤ M := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [start_cast h]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (offset_lt_one s).le

lemma band_card (h : pitchDen g n ∣ M) (s : Win g n) : (band M s).card = M := by
  have := start_le h s
  rw [band, strip_card (by omega)]
  omega

lemma band_overlap (h : pitchDen g n ∣ M) (s t : Win g n) :
    ((band M s ∩ band M t).card : ℝ) = overlap g n s t * M := by
  wlog e : offset g n s ≤ offset g n t generalizing s t
  · rw [overlap_comm, Finset.inter_comm]
    exact this t s (le_of_not_ge e)
  have est : start M s ≤ start M t := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [start_cast h, start_cast h]
    exact mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)
  have es := start_le h s
  have et := start_le h t
  have eq : band M s ∩ band M t = strip (2 * M) (start M t) (start M s + M) := by
    ext
    simp only [band, Finset.mem_inter, mem_strip]
    omega
  rw [eq, strip_card (by omega), Nat.cast_sub (by omega), Nat.cast_add, start_cast h,
    start_cast h, overlap, abs_of_nonpos (sub_nonpos.mpr e)]
  ring

end OAI.NumberTheory.Langlands.Search
