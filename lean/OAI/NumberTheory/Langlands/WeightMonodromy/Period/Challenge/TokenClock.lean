module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Clock
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.ClockBounds
import OAI.ArithmeticGeometry.Langlands.Packing

/-!
# Schedule for the arithmetic hidden packets

We hide a single token to height the initial cutoff minus tevap,
where tevap=t^90. In rank this occurs on side true (second).
The trace edge change is measured at the cutoff of the current shift.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge

open ArithmeticGeometry.Langlands

open Filter Topology Real

variable (c : Challenge)

/-- Sheet on which tokens are hidden. -/
abbrev redSide := c.P.sheet c.rank

/-- The cutoff in the receiving sheet. -/
def tierOf (t : ℕ) (l : c.C.Tags) (s : Bool) : ℕ :=
  cond s (c.n' t) (c.cut t l)

abbrev tier (t : ℕ) (l : c.C.Tags) : ℕ := c.tierOf t l c.rank

theorem tierOf_le (t : ℕ) (l : c.C.Tags) (s : Bool) :
    c.tierOf t l s ≤ c.height t s := by
  cases s
  · exact c.cut_le t l
  · exact le_rfl

/-- Token height. -/
def tev (t : ℕ) := c.tier t 0 - t^90

theorem tev_le (t : ℕ) : c.tev t ≤ c.height t c.rank :=
  (Nat.sub_le ..).trans (c.tierOf_le ..)

abbrev Cell (t : ℕ) (l : c.C.Tags) := Word c.redSide.K (c.tier t l)
abbrev Token (t : ℕ) := Word c.redSide.K (c.tev t)

private theorem tev_eq : ∀ᶠ t in atTop, c.tev t + t^90 = c.tier t 0 := by
  filter_upwards [eventually_ge_atTop 1, c.height_eventually true] with t ht ht'
  refine Nat.sub_add_cancel ?_
  rw [tier, tierOf, cut_zero, b]
  cases c.rank
  · exact pow_le_pow_right₀ ht (by decide : 90 ≤ 100)
  · exact (pow_le_pow_right₀ ht (by decide : 90 ≤ 99)).trans ht'.1

private theorem tier_lim :
    Tendsto (fun t => (c.tier t 0 : ℝ) / c.n t) atTop
      (𝓝 (cond c.rank c.ratio c.ε)) := by
  unfold tier tierOf
  cases c.rank
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [cut_zero]
    exact (c.b_div_n ht).symm
  · exact c.tendsto_ratio

theorem tev_lim :
    Tendsto (fun t => (c.tev t : ℝ) / c.n t) atTop
      (𝓝 (cond c.rank c.ratio c.ε)) := by
  have h : Tendsto (fun t : ℕ => (t : ℝ)^90 / c.n t) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℕ => (t : ℝ)^10) atTop atTop :=
      (tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop
    apply ((h₀.const_mul_atTop (Nat.cast_pos.mpr c.N_pos)).inv_tendsto_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [n, Nat.cast_mul, Nat.cast_pow]
    rw [show 100 = 10 + 90 from rfl, pow_add, ← mul_assoc,
      div_mul_eq_div_div_swap, div_self (by positivity), one_div]
    rfl
  have h' := c.tier_lim.sub h
  rw [sub_zero] at h'
  apply h'.congr'
  filter_upwards [c.tev_eq] with t ht
  rw [←ht]
  push_cast
  rw [add_div, add_sub_cancel_right]

theorem token_lim :
    Tendsto (fun t => log (Nat.card (c.Token t)) / log (Nat.card (c.First t)))
      atTop (𝓝 c.hidden) := by
  let b := log c.redSide.codec.base / log c.P.first.codec.base
  have e : cond c.rank c.ratio c.ε * b = c.hidden := by
    have h := (log_pos c.P.first.codec.one_lt_base).ne'
    unfold b hidden redSide
    cases c.rank
    · rw [show c.P.sheet false = c.P.first from rfl,
        div_self h, mul_one]
      rfl
    · change (log _ / log _) * (log c.P.second.codec.base / _) = 1
      exact div_mul_div_cancel₀ (log_pos c.P.second.codec.one_lt_base).ne' |>.trans (div_self h)
  rw [← e]
  apply (c.tev_lim.mul_const b).congr
  intro t
  rw [c.redSide.codec.card, c.P.first.codec.card]
  simp only [Real.log_pow]
  rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  exact div_mul_div_comm ..

private theorem p_one_lt : (1 : ℝ) < c.P.p := by
  exact_mod_cast (Fact.out : Nat.Prime c.P.p).one_lt

private theorem Q_one_lt : (1 : ℝ) < c.P.Q := by
  exact_mod_cast one_lt_resCard c.P.L

private theorem slack (D : ℝ) (hD : 0 < D) :
    ∀ᶠ t : ℕ in atTop,
      (c.P.p : ℝ) ^ (t^70) * D ≤ c.redSide.codec.base ^ (t^90) := by
  have h₀ : Tendsto (fun t : ℕ => (t : ℝ)^20 * log c.redSide.codec.base) atTop atTop :=
    ((tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (log_pos c.redSide.codec.one_lt_base)
  filter_upwards [eventually_ge_atTop 1,
    h₀.eventually (eventually_ge_atTop (log c.P.p + |log D|))] with t ht h
  have hp : 0 < (c.P.p : ℝ) := zero_lt_one.trans c.p_one_lt
  rw [← log_le_log_iff (by positivity) (pow_pos c.redSide.codec.base_pos _),
    log_mul (by positivity) hD.ne', log_pow, log_pow]
  push_cast
  rw [show 90 = 70 + 20 from rfl, pow_add, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_add]
  exact add_le_add le_rfl ((le_abs_self _).trans <| le_mul_of_one_le_left
    (abs_nonneg _) (one_le_pow₀ (by exact_mod_cast ht)))

private theorem offset (t : ℕ) :
    (c.P.Q : ℝ) ^ (c.P.α * (c.P.first.k * c.M * t^100)) =
      c.P.first.codec.base ^ (c.P.δ * (c.P.f * c.P.α) * c.M * t^100) := by
  have h : c.P.first.codec.base ^ c.P.δ = (c.P.p : ℝ) ^ c.P.first.k := by
    rw [← c.P.first_ell]
    exact c.P.first.codec.base_pow_degree
  rw [mul_assoc (c.P.δ * _) c.M, mul_assoc c.P.δ, pow_mul _ c.P.δ, h, Spread.Q, c.P.q_eq,
    Nat.cast_pow, ← pow_mul, ← pow_mul]
  congr 1
  ac_rfl

private theorem tier_price (t : ℕ) (l : c.C.Tags) :
    c.redSide.codec.base ^ (c.tier t 0) * (c.P.Q : ℝ) ^ (c.P.α * c.shift t l) ≤
      (c.P.Q : ℝ) ^ (c.P.α * (c.m + c.j₀)) * c.redSide.codec.base ^ (c.tier t l) := by
  simp only [tier, tierOf, cut_zero, shift]
  rw [cut]
  split
  case isTrue =>
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c.Q_one_lt.le
      (Nat.mul_le_mul_left _ (by omega))) (pow_nonneg c.redSide.codec.base_pos.le _)
  case isFalse =>
    unfold redSide b late B
    cases c.rank
    · simp only [Bool.cond_false]
      rw [show c.P.sheet false = c.P.first from rfl]
      rw [Nat.mul_add, pow_add, c.offset, mul_left_comm, Nat.add_mul, one_mul, pow_add]
      have hb := c.P.first.codec.base_pos
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c.Q_one_lt.le
        (Nat.mul_le_mul_left _ (by omega))) (by positivity)
    · simp only [Bool.cond_true]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c.Q_one_lt.le
        (Nat.mul_le_mul_left _ (by omega))) (pow_nonneg (c.P.sheet true).codec.base_pos.le _)

theorem token_price :
    ∀ᶠ t in atTop, ∀ l, c.redSide.codec.base ^ (c.tev t) *
      ((c.P.p : ℝ) ^ (t^70) * (c.P.Q : ℝ) ^ (c.P.α * c.shift t l))
      ≤ c.redSide.codec.base ^ (c.tier t l) := by
  let D := (c.P.Q : ℝ) ^ (c.P.α * (c.m + c.j₀))
  have hD : 0 < D := pow_pos (zero_lt_one.trans c.Q_one_lt) _
  filter_upwards [c.slack D hD, c.tev_eq] with t h ht
  intro l
  refine (mul_le_mul_iff_right₀ hD).mp ?_
  refine le_trans ?_ (c.tier_price t l)
  rw [← ht, pow_add, mul_assoc, mul_left_comm D, mul_left_comm D, ← mul_assoc _ D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity))
    (pow_nonneg c.redSide.codec.base_pos.le _)

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge
