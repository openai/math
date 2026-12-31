module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Spools

/-!
# Auxiliary window schedule

Dyadic multipliers tending to infinity. For each multiplier we need
three subdivisions: broad to source (many copies), source to target
(count determined by the Jensen ratio), target to narrow (many copies).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Filter

/-- One experiment built for these shifts in a transfer phase. -/
structure Jump (r : Run) where
  phase : Phase
  j : ℕ → ℕ
  le (i : ℕ) : j i ≤ (r.dial i).targetShift phase

namespace Jump

def herm (r : Run) : Jump r where
  phase := .herm
  j _ := 0
  le _ := Nat.zero_le _

def finish (r : Run) (k : r.C.Tags) : Jump r where
  phase := .finish
  j i := r.shift i k
  le i := (r.c.shift_lt (r.t i) k).le

variable {r : Run} (q : Jump r)

/-- Target shift. -/
abbrev k (i : ℕ) := (r.dial i).targetShift q.phase

def src (i : ℕ) : ℕ := (r.dial i).source q.phase (q.j i)

def tgt (i : ℕ) : ℕ := (r.dial i).target q.phase

lemma src_pos (i) : 0 < q.src i := (r.dial_positive i).source_pos

lemma tgt_pos (i) : 0 < q.tgt i := (r.dial_positive i).target_pos

/-- The exact ratio of the auxiliary source and target widths. -/
def count (i : ℕ) : ℕ :=
  (r.dial i).Ns * (r.dial i).Q ^ (q.k i - q.j i)

lemma count_pos (i) : 0 < q.count i :=
  Nat.mul_pos (r.dial_positive i).Ns_pos (pow_pos (r.dial_positive i).Q_pos _)

lemma tgt_eq (i) : q.tgt i = q.src i * q.count i := by
  unfold tgt src count Dial.source Dial.target Dial.charge k
  conv_lhs => rw [← Nat.add_sub_of_le (q.le i), pow_add]
  ac_rfl

def mag (m : ℕ) : PosReal := ⟨2 ^ m, by positivity⟩

lemma mag_top : Tendsto mag atTop atTop :=
  tendsto_atTop.mpr fun a =>
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (eventually_ge_atTop (a : ℝ))

variable (W : ℕ → PosReal)

abbrev broad := r.primary W q.phase.broad

abbrev narrow := r.primary W q.phase.narrow

def Us := narrower W q.src q.src_pos

def Ut := narrower W q.tgt q.tgt_pos

def stepS (m : ℕ) : Spool := ⟨q.Us W, mag m⟩

def stepT (m : ℕ) : Spool := ⟨q.Ut W, mag m⟩

variable (m : ℕ)

lemma stepS_val (i) :
    ((q.stepS W m).width i : ℝ) = 2 ^ m * (W i / (q.src i : ℝ)) := rfl

lemma stepT_val (i) :
    ((q.stepT W m).width i : ℝ) = 2 ^ m * (W i / (q.tgt i : ℝ)) := rfl

lemma src_bright : r.Bright W q.j (q.stepS W m).width := by
  apply r.bright_of_cap
  intro i
  refine ⟨_, q.src_pos i, (r.dial_positive i).source_le_cap _ _, ?_⟩
  rw [stepS_val]
  exact le_mul_of_one_le_left (q.Us W i).2.le (one_le_pow₀ one_le_two)

lemma tgt_bright : r.Bright W q.k (q.stepT W m).width := by
  apply r.bright_of_cap
  intro i
  refine ⟨_, q.tgt_pos i, (r.dial_positive i).target_le_cap _, ?_⟩
  rw [stepT_val]
  exact le_mul_of_one_le_left (q.Ut W i).2.le (one_le_pow₀ one_le_two)

lemma stepS_small :
    ∀ᶠ i in UFrame.omega.f,
      ((q.stepS W m).width i : ℝ) ≤ W i / (r.P.Q : ℝ) ^ q.j i := by
  filter_upwards [r.t_ultra.eventually (eventually_ge_atTop m)] with i hi
  have hl : 2 ^ m * r.P.Q ^ q.j i ≤ q.src i :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)).trans
      (Nat.le_mul_of_pos_left _ (r.win_pos q.phase.broad i))
  rw [stepS_val, mul_comm, div_mul_eq_mul_div, ← div_div_eq_mul_div]
  apply div_le_div_of_nonneg_left (W i).2.le
    (pow_pos (Nat.cast_pos.mpr (r.dial_positive i).Q_pos) _)
  exact (le_div_iff₀' (by positivity)).mpr (by exact_mod_cast hl)

lemma stepT_small :
    ∀ᶠ i in UFrame.omega.f,
      ((q.stepT W m).width i : ℝ) ≤ W i / (r.P.Q : ℝ) ^ q.k i := by
  filter_upwards [r.t_ultra.eventually (eventually_ge_atTop m)] with i hi
  have hm : 2 ^ m ≤ (r.dial i).Z * (r.dial i).Ns :=
    (Nat.pow_le_pow_right (by decide) hi).trans
      (Nat.le_mul_of_pos_right _ (r.dial_positive i).Ns_pos)
  have hl : 2 ^ m * r.P.Q ^ q.k i ≤ q.tgt i :=
    (Nat.mul_le_mul_right _ hm).trans (Nat.le_mul_of_pos_left _ (r.win_pos q.phase.broad i))
  rw [stepT_val, mul_comm, div_mul_eq_mul_div, ← div_div_eq_mul_div]
  apply div_le_div_of_nonneg_left (W i).2.le
    (pow_pos (Nat.cast_pos.mpr (r.dial_positive i).Q_pos) _)
  exact (le_div_iff₀' (by positivity)).mpr (by exact_mod_cast hl)

lemma step_ratio (i) :
    ((q.stepS W m).width i : ℝ) = q.count i * ((q.stepT W m).width i : ℝ) := by
  rw [stepS_val, stepT_val, q.tgt_eq, Nat.cast_mul, ← div_div,
    mul_left_comm (q.count i : ℝ), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (q.count_pos i).ne')]

def mid : WidthDiv UFrame.omega (q.stepS W m).width (q.stepT W m).width where
  n i := ⟨q.count i, q.count_pos i⟩
  eventually_eq := Eventually.of_forall (q.step_ratio W m)

def up : WidthDiv UFrame.omega (q.broad W).width (q.stepS W m).width where
  n i := ⟨2 ^ (r.t i - m) * (r.dial i).Q ^ q.j i,
    Nat.mul_pos (by positivity) (pow_pos (r.dial_positive i).Q_pos _)⟩
  eventually_eq := by
    filter_upwards [r.t_ultra.eventually (eventually_ge_atTop m)] with i hi
    let z := (r.dial i).Q ^ q.j i
    change _ = ((2 ^ (r.t i - m) * z : ℕ) : ℝ) * _
    have hc : q.src i = r.win q.phase.broad i * ((r.dial i).Z * z) := rfl
    have hz : 0 < (r.dial i).Z * z :=
      Nat.mul_pos (r.dial i).Z_pos (pow_pos (r.dial_positive i).Q_pos _)
    have he : ((2 ^ (r.t i - m) * z : ℕ) : ℝ) * 2 ^ m =
        (((r.dial i).Z * z : ℕ) : ℝ) := by
      exact_mod_cast show (2 ^ (r.t i - m) * z) * 2 ^ m = 2 ^ r.t i * z by
        rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hi]
    rw [Run.primary_value, stepS_val, ← mul_assoc, he, hc,
      Nat.cast_mul (r.win _ _) _, ← div_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hz.ne')]

def down : WidthDiv UFrame.omega (q.stepT W m).width (q.narrow W).width where
  n i := ⟨2 ^ m * (r.dial i).Z, Nat.mul_pos (by positivity) (r.dial i).Z_pos⟩
  eventually_eq := Eventually.of_forall fun i => by
    change _ = ((2 ^ m * (r.dial i).Z : ℕ) : ℝ) * _
    have he : r.win q.phase.narrow i = q.tgt i * (r.dial i).Z :=
      (r.dial i).win_narrow _
    rw [stepT_val, Run.primary_value, he, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_mul, mul_assoc, ← div_div,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (r.dial i).Z_pos.ne')]

lemma up_top : Tendsto (q.up W m).n UFrame.omega.f atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [r.t_ultra.eventually (eventually_ge_atTop (a + m))] with i hi
  exact (show (a : ℕ) ≤ r.t i - m by omega).trans (Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ (pow_pos (r.dial_positive i).Q_pos _)))

lemma down_top : Tendsto (q.down W m).n UFrame.omega.f atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [r.t_ultra.eventually (eventually_ge_atTop (a : ℕ))] with i hi
  exact hi.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)))

end Jump

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
