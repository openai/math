module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Horizon

/-!
# Tape depths and elementary rate estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open Real Filter Topology

set_option autoImplicit false

variable {I : Type} {a b c : ℝ} {f g : I → ℝ}

/-- Word depth to give size approximately exp(aT) at radix b. -/
def layers (b a T : ℝ) : ℕ := ⌈a/log b * T⌉₊

theorem layers_mono (hb : 1 < b) (ha : a ≤ c) {T} (hT : 0 ≤ T) :
    layers b a T ≤ layers b c T :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ha (log_pos hb).le) hT)

/-- Integer of size approximately exp(aT). -/
def capExp (a T : ℝ) : ℕ := ⌈exp (a*T)⌉₊

theorem capExp_pos (a T : ℝ) : 0 < capExp a T :=
  Nat.ceil_pos.mpr (exp_pos _)

namespace Horizon

variable (s : Horizon I)

theorem layers_slope (hb : 1 < b) (ha : 0 ≤ a) :
    Tendsto (fun i => (layers b a (s.T i) : ℝ) / s.T i) s.F (𝓝 (a/log b)) := by
  have h := s.slope (a/log b)
  have h' := h.add (s.small 1)
  rw [add_zero] at h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h h'
  · filter_upwards [s.large 0] with i hi
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) hi.le
  · filter_upwards [s.large 0] with i hi
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one
      (mul_nonneg (div_nonneg ha (log_pos hb).le) hi.le)).le hi.le

theorem layers_rate (hb : 1 < b) (ha : 0 ≤ a) :
    s.Rate a (fun i => b ^ layers b a (s.T i)) := by
  refine ⟨Eventually.of_forall fun _ => pow_pos (zero_lt_one.trans hb) _, ?_⟩
  have h := (s.layers_slope hb ha).mul_const (log b)
  rw [div_mul_cancel₀ _ (log_pos hb).ne'] at h
  simpa only [log_pow, div_mul_eq_mul_div] using h

theorem cap_rate (ha : 0 ≤ a) : s.Rate a (fun i => (capExp a (s.T i) : ℝ)) := by
  have h := s.exponential a
  have h' := (s.pos_rate (a := 2) (by norm_num)).mul h
  rw [zero_add] at h'
  apply h.sandwich h'
  filter_upwards [s.large 0] with i hi
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_⟩
  rw [two_mul]
  exact add_le_add_right (one_le_exp (mul_nonneg ha hi.le)) _

theorem super (a) : s.Up a (fun i => exp (-(s.T i ^ 2))) := by
  intro b _
  filter_upwards [s.large 0, s.large (-b)] with i hi hj
  rw [abs_of_pos (exp_pos _), exp_le_exp, sq, ← neg_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hi.le

theorem sublinear (ha : a < 1) :
    Tendsto (fun i => s.T i ^ a / s.T i) s.F (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp s.tends).congr' ?_
  filter_upwards [s.large 0] with i hi
  dsimp only [Function.comp_apply]
  rw [neg_sub, Real.rpow_sub hi, Real.rpow_one]

theorem slope_of_close (hg : Tendsto (fun i => g i / s.T i) s.F (𝓝 a)) (b)
    (h : ∀ᶠ i in s.F, |f i - g i| ≤ b) :
    Tendsto (fun i => f i / s.T i) s.F (𝓝 a) := by
  have h₁ := hg.sub (s.small b)
  have h₂ := hg.add (s.small b)
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [h, s.large 0] with i hi ht
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hi).1]) ht.le
  · filter_upwards [h, s.large 0] with i hi ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hi).2]) ht.le

variable {s}

/-- Raising rate-zero expressions to a fixed power preserves
exponent of small differences. -/
theorem Up.pow_sub (hf : s.Up 0 f) (hg : s.Up 0 g)
    (h : s.Up a (fun i => f i - g i)) (n : ℕ) :
    s.Up a (fun i => f i ^ n - g i ^ n) := by
  induction n with
  | zero => simpa using s.zero_up a
  | succ n ih =>
    have h₁ := ih.mul hf
    have h₂ := (hg.pow n).mul h
    rw [add_zero] at h₁
    rw [mul_zero, zero_add] at h₂
    refine (h₁.add h₂).congr (Eventually.of_forall fun i => ?_)
    ring

theorem Up.exp_sub (hf : s.Up a f) (ha : a < 0) :
    s.Up a (fun i => exp (f i) - 1) :=
  (hf.abs.const_mul 2).bound <| by
    filter_upwards [hf.lt (s.pos_rate one_pos) ha] with i hi
    exact Real.abs_exp_sub_one_le hi.le

end Horizon

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
