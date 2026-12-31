module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential rates along a filter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

set_option autoImplicit false

open Real Filter Topology

/-- Index set of tests as scale tends to infinity. -/
structure Horizon (I : Type) where
  T : I → ℝ
  F : Filter I
  tends : Tendsto T F atTop

namespace Horizon

variable {I : Type} {a b c : ℝ} {f g : I → ℝ}

def day : Horizon ℝ := ⟨id, atTop, tendsto_id⟩

def on (T : I → ℝ) : Horizon I := ⟨T, comap T atTop, tendsto_comap⟩

variable (s : Horizon I)

theorem large (a) : ∀ᶠ i in s.F, a < s.T i := s.tends.eventually (eventually_gt_atTop _)

theorem small (a : ℝ) : Tendsto (fun i => a / s.T i) s.F (𝓝 0) :=
  tendsto_const_nhds.div_atTop s.tends

theorem slope (a : ℝ) : Tendsto (fun i => a * s.T i / s.T i) s.F (𝓝 a) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [s.large 0] with i hi
  exact (mul_div_cancel_right₀ _ hi.ne').symm

/-- Exponential upper rate at most a. -/
def Up (a : ℝ) (f : I → ℝ) : Prop :=
  ∀ b, a < b → ∀ᶠ i in s.F, |f i| ≤ exp (b * s.T i)

/-- Exact exponential rate a, positive quantity. -/
structure Rate (a : ℝ) (f : I → ℝ) : Prop where
  pos : ∀ᶠ i in s.F, 0 < f i
  lim : Tendsto (fun i => log (f i) / s.T i) s.F (𝓝 a)

namespace Rate

variable {s}
theorem mul (hf : s.Rate a f) (hg : s.Rate b g) :
    s.Rate (a+b) (fun i => f i * g i) := by
  refine ⟨(hf.pos.and hg.pos).mono (fun _ h => mul_pos h.1 h.2), ?_⟩
  refine (hf.lim.add hg.lim).congr' ?_
  filter_upwards [hf.pos, hg.pos] with i hi hj
  rw [log_mul hi.ne' hj.ne', add_div]

theorem inv (hf : s.Rate a f) : s.Rate (-a) (fun i => (f i)⁻¹) := by
  refine ⟨hf.pos.mono (fun _ => inv_pos.mpr), hf.lim.neg.congr' (Eventually.of_forall ?_)⟩
  intro i
  dsimp only
  rw [log_inv, neg_div]

theorem div (hf : s.Rate a f) (hg : s.Rate b g) :
    s.Rate (a-b) (fun i => f i / g i) := by
  simp only [div_eq_mul_inv, sub_eq_add_neg]
  exact hf.mul hg.inv

theorem pow (hf : s.Rate a f) (n : ℕ) :
    s.Rate (n*a) (fun i => f i ^ n) := by
  refine ⟨hf.pos.mono (fun i hi => pow_pos hi _), ?_⟩
  simp only [log_pow, mul_div_assoc]
  exact hf.lim.const_mul _

theorem rpow (hf : s.Rate a f) (r : ℝ) :
    s.Rate (r*a) (fun i => f i ^ r) := by
  refine ⟨hf.pos.mono (fun i hi => rpow_pos_of_pos hi _), ?_⟩
  refine (hf.lim.const_mul r).congr' ?_
  filter_upwards [hf.pos] with i hi
  rw [log_rpow hi, mul_div_assoc]

theorem up (hf : s.Rate a f) : s.Up a f := by
  intro b hab
  filter_upwards [hf.pos, s.large 0, hf.lim.eventually (gt_mem_nhds hab)] with i hi hT h
  rw [abs_of_pos hi, ← log_le_iff_le_exp hi, ← div_le_iff₀ hT]
  exact h.le

theorem lower (hf : s.Rate a f) (hb : b < a) : ∀ᶠ i in s.F, exp (b * s.T i) < f i := by
  filter_upwards [hf.pos, s.large 0, hf.lim.eventually (lt_mem_nhds hb)] with i hi hT h
  rw [← lt_log_iff_exp_lt hi, ← lt_div_iff₀ hT]
  exact h

theorem sandwich {k : I → ℝ} (hf : s.Rate a f) (hg : s.Rate a g)
    (h : ∀ᶠ i in s.F, f i ≤ k i ∧ k i ≤ g i) : s.Rate a k := by
  have p : ∀ᶠ i in s.F, 0 < k i := (hf.pos.and h).mono fun _ hi => hi.1.trans_le hi.2.1
  refine ⟨p, tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.lim hg.lim ?_ ?_⟩
  · filter_upwards [hf.pos, h, s.large 0] with i hi h hT
    exact div_le_div_of_nonneg_right (log_le_log hi h.1) hT.le
  · filter_upwards [p, h, s.large 0] with i hi h hT
    exact div_le_div_of_nonneg_right (log_le_log hi h.2) hT.le

end Rate

theorem pos_rate (ha : 0 < a) : s.Rate 0 (fun _ => a) :=
  ⟨Eventually.of_forall fun _ => ha, s.small _⟩

theorem rate_exp (h : Tendsto (fun i => f i / s.T i) s.F (𝓝 a)) :
    s.Rate a (fun i => exp (f i)) :=
  ⟨Eventually.of_forall fun _ => exp_pos _, by simpa only [log_exp]⟩

theorem exponential (a : ℝ) : s.Rate a (fun i => exp (a*s.T i)) :=
  s.rate_exp (s.slope a)

theorem T_rate : s.Rate 0 s.T := by
  refine ⟨s.large 0, ?_⟩
  exact isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp s.tends

namespace Up

variable {s}

theorem lt (hf : s.Up a f) (hg : s.Rate b g) (hab : a < b) : ∀ᶠ i in s.F, |f i| < g i := by
  obtain ⟨c, hc, hc'⟩ := exists_between hab
  exact ((hf c hc).and (hg.lower hc')).mono fun _ h => h.1.trans_lt h.2

theorem le (hf : s.Up a f) (hg : s.Rate b g) (hab : a < b) : ∀ᶠ i in s.F, f i ≤ g i :=
  (hf.lt hg hab).mono fun _ h => (le_abs_self _).trans h.le

theorem small (hf : s.Up a f) (ha : a < 0) : Tendsto f s.F (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro b hb
  simpa only [Real.dist_eq, sub_zero] using hf.lt (s.pos_rate hb) ha

theorem relax (hf : s.Up a f) (h : a ≤ b) : s.Up b f :=
  fun c hc => hf c (h.trans_lt hc)

theorem congr (hf : s.Up a f) (h : ∀ᶠ i in s.F, g i = f i) : s.Up a g := by
  intro b hb
  filter_upwards [hf b hb, h] with i hi he
  rw [he]
  exact hi

theorem bound (hf : s.Up a f) (h : ∀ᶠ i in s.F, |g i| ≤ f i) : s.Up a g :=
  fun b hb => (h.and (hf b hb)).mono fun _ hi => hi.1.trans ((le_abs_self _).trans hi.2)

theorem bound_nn (hf : s.Up a f) (h : ∀ᶠ i in s.F, 0 ≤ g i ∧ g i ≤ f i) : s.Up a g :=
  hf.bound <| h.mono fun _ hi => (abs_of_nonneg hi.1).le.trans hi.2

theorem abs (hf : s.Up a f) : s.Up a (fun i => |f i|) :=
  fun b hb => by simpa only [abs_abs] using hf b hb

theorem neg (hf : s.Up a f) : s.Up a (fun i => -f i) :=
  fun b hb => by simpa only [abs_neg] using hf b hb

theorem mul (hf : s.Up a f) (hg : s.Up b g) : s.Up (a+b) (fun i => f i*g i) := by
  intro c hc
  let d := (a + c - b) / 2
  have hd : a < d := by unfold d; linarith
  have hd' : b < c - d := by unfold d; linarith
  filter_upwards [hf d hd, hg (c-d) hd'] with i hi hj
  rw [abs_mul]
  refine (mul_le_mul hi hj (abs_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, ← add_mul, add_sub_cancel]

theorem div (hf : s.Up a f) (hg : s.Rate b g) : s.Up (a-b) (fun i => f i / g i) := by
  simp only [div_eq_mul_inv, sub_eq_add_neg]
  exact hf.mul hg.inv.up

theorem pow (hf : s.Up a f) (n : ℕ) : s.Up (n*a) (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using (s.pos_rate one_pos).up
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf

theorem add (hf : s.Up a f) (hg : s.Up a g) : s.Up a (fun i => f i + g i) := by
  intro c hc
  obtain ⟨b, hb, hb'⟩ := exists_between hc
  have h := ((s.pos_rate (show (0:ℝ) < 2 by norm_num)).mul (s.exponential b)).up.le
    (s.exponential c) (by simpa using hb')
  filter_upwards [hf b hb, hg b hb, h] with i hi hj h
  exact (abs_add_le _ _).trans ((add_le_add hi hj).trans ((two_mul _).symm.le.trans h))

theorem sub (hf : s.Up a f) (hg : s.Up a g) : s.Up a (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Up

theorem zero_up (a : ℝ) : s.Up a (fun _ => 0) :=
  fun _ _ => Eventually.of_forall fun _ => (abs_zero.le.trans (exp_pos _).le)

theorem const (a : ℝ) : s.Up 0 (fun _ => a) :=
  (s.pos_rate (a := |a|+1) (by positivity)).up.bound
    (Eventually.of_forall fun _ => le_add_of_nonneg_right zero_le_one)

theorem Up.const_mul {s : Horizon I} (hf : s.Up a f) (c : ℝ) :
    s.Up a (fun i => c * f i) := by
  simpa only [zero_add] using (s.const c).mul hf

variable {J : Type}

theorem sum [Fintype J] {f : I → J → ℝ} (h : ∀ j, s.Up a (fun i => f i j)) :
    s.Up a (fun i => ∑ j, f i j) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simpa using s.zero_up a
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

theorem select [Finite J] {f : I → J → ℝ} (h : ∀ j, s.Up a (fun i => f i j))
    (j : I → J) : s.Up a (fun i => f i (j i)) := by
  intro b hb
  filter_upwards [eventually_all.mpr (fun j => h j b hb)] with i hi
  exact hi (j i)

end Horizon

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
