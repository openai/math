module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Shutter
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

/-!
# Detector profiles and strips in blade coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade

variable (b : Blade)

/-- Outer edges of the normalizer surcharge strip. -/
def lo := b.a * (1 - 3 * b.w)

def hi := b.c + 3 * b.a * b.w

theorem lo_lt : b.lo < b.a :=
  mul_lt_of_lt_one_right b.a_pos
    (sub_lt_self _ (mul_pos (by norm_num) b.w_pos))

theorem hi_gt : b.c < b.hi :=
  lt_add_of_pos_right _ (mul_pos (mul_pos (by norm_num) b.a_pos) b.w_pos)

theorem lo_bound : b.a ≤ 4 * b.lo := by
  unfold lo
  linear_combination 12 * mul_le_mul_of_nonneg_left b.w_le b.a_pos.le

theorem lo_pos : 0 < b.lo :=
  pos_of_mul_pos_right (b.a_pos.trans_le b.lo_bound) (by norm_num)

/-- Primary affines; `F` at the base, `G` at the primary clause. -/
def F (z : ℂ) := (b.u z - b.a) / b.w + 2 * b.a
def G (z : ℂ) := (b.c - b.u z) / b.w + 2 * b.a

def θ := (1 / 2) / b.n

/-- Buttress taps profile. -/
def wall (x : ℝ) := max (-b.a - (1 / 2) * x) (-b.a - (3 / 2) * x)

/-- Detector profile at scale one. Vertical guards use shallow slope θ. -/
def eye (z : ℂ) (x : ℝ) := min (b.F z - x) (max (b.wall x)
  (min (b.G z - x) (b.θ * (b.rim z - x))))

theorem θ_pos : 0 < b.θ := div_pos (by norm_num) b.n_pos

theorem θ_le : b.θ ≤ 1 / 2 :=
  div_le_self (by norm_num) b.n_ge

theorem pulse_le_two (z : ℂ) : b.pulse z ≤ 2 * b.a := by
  rcases (b.pulse_nonneg z).eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg (by norm_num) b.a_pos.le
  have : b.pulse z ≤ b.c :=
    (b.pulse_le z).trans ((b.radius h).le.trans (b.pulse_pos_iff.mp h).1.2.le)
  calc
    _ ≤ b.c := this
    _ ≤ b.a * 2 := mul_le_mul_of_nonneg_left (by linarith [b.w_le]) b.a_pos.le
    _ = _ := mul_comm ..

theorem grip {z : ℂ} (h : 0 < b.pulse z) :
    b.pulse z ≤ b.F z ∧ b.pulse z ≤ b.G z := by
  obtain ⟨h1,h2⟩ := (b.pulse_pos_iff.mp h).1
  exact ⟨(b.pulse_le_two z).trans
    (le_add_of_nonneg_left (div_nonneg (sub_pos.mpr h1).le b.w_pos.le)),
    (b.pulse_le_two z).trans
    (le_add_of_nonneg_left (div_nonneg (sub_pos.mpr h2).le b.w_pos.le))⟩

theorem wall_falls : Falls b.θ 2 b.wall :=
  (Falls.line _ b.θ_le (by norm_num)).max
    (Falls.line _ (b.θ_le.trans (by norm_num)) (by norm_num))

theorem falls (z : ℂ) : Falls b.θ 2 (b.eye z) := by
  have h (a : ℝ) : Falls b.θ 2 (fun x => a - x) := by
    simpa only [one_mul] using Falls.line a (b.θ_le.trans (show (1 : ℝ)/2 ≤ 1 by norm_num))
      (show (1 : ℝ) ≤ 2 by norm_num)
  refine (h _).min (b.wall_falls.max ((h _).min ?_))
  simp only [mul_sub]
  exact Falls.line _ le_rfl (b.θ_le.trans (by norm_num))

theorem shutter {R S : ℝ} (hR : 0 < R) (hS : R * 2 < S) (z : ℂ) :
    Shutter (fun x => R * b.eye z x) (b.pulse z) (R * b.θ) (R * 2) S := by
  have hwall : b.wall (b.pulse z) ≤ 0 :=
    max_le (by linarith [b.pulse_nonneg z, b.a_pos]) (by linarith [b.pulse_nonneg z, b.a_pos])
  have hnp : b.eye z (b.pulse z) ≤ 0 :=
    min_le_of_right_le <| max_le hwall <| min_le_of_right_le <|
      mul_nonpos_of_nonneg_of_nonpos b.θ_pos.le (sub_nonpos.mpr (le_max_left ..))
  refine ⟨b.pulse_nonneg z, mul_nonneg hR.le b.θ_pos.le,
    mul_le_mul_of_nonneg_left (b.θ_le.trans (by norm_num)) hR.le,
    hS, (b.falls z).scale hR.le, mul_nonpos_of_nonneg_of_nonpos hR.le hnp, ?_⟩
  intro hp
  have hr : b.pulse z ≤ b.rim z := by
    rw [pulse] at hp ⊢
    exact max_le le_rfl ((lt_max_iff.mp hp).resolve_right (lt_irrefl _)).le
  exact mul_eq_zero_of_right _ <| hnp.antisymm <|
    le_min (sub_nonneg.mpr (b.grip hp).1) <| le_max_of_le_right <|
      le_min (sub_nonneg.mpr (b.grip hp).2)
        (mul_nonneg b.θ_pos.le (sub_nonneg.mpr hr))

theorem F_eq (z : ℂ) : b.F z + b.a = (b.u z - b.lo) / b.w := by
  unfold F lo
  field_simp [b.w_pos.ne']
  ring

theorem G_eq (z : ℂ) : b.G z + b.a = (b.hi - b.u z) / b.w := by
  unfold G hi
  field_simp [b.w_pos.ne']
  ring

theorem wide {z : ℂ} {x : ℝ} (h : b.wall x < b.F z - x) :
    b.lo < b.u z ∧ |x| ≤ (2 / b.w) * b.u z := by
  obtain ⟨hl,hr⟩ := max_lt_iff.mp h
  have hx : |x| < 2 * (b.F z + b.a) := abs_lt.mpr
    ⟨by linear_combination 2 * hr, by linear_combination 2 * hl⟩
  rw [b.F_eq] at hx
  have hf := pos_of_mul_pos_right ((abs_nonneg x).trans_lt hx) (by norm_num)
  refine ⟨sub_pos.mp ((div_pos_iff_of_pos_right b.w_pos).mp hf), hx.le.trans ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_self _ b.lo_pos.le) b.w_pos.le)
    (by norm_num)

theorem span : b.hi - b.lo = 7 * b.a * b.w := by unfold lo hi c; ring

theorem narrow {z : ℂ} {x : ℝ} (h : b.wall x < b.F z - x) (g : b.wall x < b.G z - x) :
    b.lo < b.u z ∧ b.u z < b.hi ∧ |x| ≤ 56 * b.u z := by
  obtain ⟨hl,hr⟩ := max_lt_iff.mp g
  have hx : |x| < 2 * (b.G z + b.a) := abs_lt.mpr
    ⟨by linear_combination 2 * hr, by linear_combination 2 * hl⟩
  rw [b.G_eq] at hx
  have hf := pos_of_mul_pos_right ((abs_nonneg x).trans_lt hx) (by norm_num)
  have hlo := (b.wide h).1
  refine ⟨hlo, sub_pos.mp ((div_pos_iff_of_pos_right b.w_pos).mp hf), hx.le.trans ?_⟩
  calc
    _ ≤ 2 * ((b.hi - b.lo) / b.w) := by gcongr; exact b.w_pos.le
    _ ≤ _ := by
      rw [b.span, mul_div_cancel_right₀ _ b.w_pos.ne']
      linear_combination 14 * b.lo_bound + 56 * hlo.le

theorem margin_ge : 1 ≤ b.margin := by
  rw [margin, Real.le_log_iff_exp_le (div_pos (by norm_num) b.w_pos), le_div_iff₀ b.w_pos]
  calc
    _ ≤ 3 * (1 / 4) := mul_le_mul (by linarith [Real.exp_one_lt_d9])
      b.w_le b.w_pos.le (by norm_num)
    _ ≤ _ := by norm_num


end OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade
