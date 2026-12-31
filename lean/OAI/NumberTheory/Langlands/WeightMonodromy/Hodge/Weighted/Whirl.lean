module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Start

/-!
# Scales for high-side markers

T = global sparse scale; H = width;
U ≪ exp T dominates powers of T.
The band starts at U^100. Thin by U^4. Thus:
* marker order ≳ U^4, enough movement at width 1/U^97;
* contact budget ≲ T/U^4, so defects stay small
  even at width 1/U^99.
This fits broad, terminal and center widths when band index z = m.
For an auxiliary high side at shorter z, just broad.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Real _root_.Filter

namespace Whirl

def T (m : ℕ) : ℝ := (m : ℝ)^4
def H (m : ℕ) : ℝ := T m ^ 1024
def U (p z : ℕ) : ℝ := (p : ℝ)^z
def y (p z : ℕ) : ℝ := log (start p z)
def b (p m z : ℕ) : ℝ := T m / U p z ^ 4
def tiny (p z : ℕ) : ℝ := 1 / U p z ^ 99
def thinBy (p z : ℕ) : ℕ := p ^ (4 * z)

theorem T_top : Tendsto T atTop atTop :=
  (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop

variable {p m z : ℕ} [Fact p.Prime] {L : ℝ}

omit [Fact p.Prime] in
lemma thinBy_eq : (thinBy p z : ℝ) = U p z ^ 4 := by
  rw [thinBy, Nat.cast_pow, mul_comm, pow_mul, U]

lemma U_one : 1 ≤ U p z := one_le_pow₀ (p_one p).le

lemma U_pos : 0 < U p z := zero_lt_one.trans_le U_one

lemma tiny_pos : 0 < tiny p z := one_div_pos.mpr (pow_pos U_pos _)

lemma tiny_le : tiny p z ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ U_one) (pow_nonneg U_pos.le _)

lemma y_nonneg : 0 ≤ y p z := log_nonneg (start_ge_one ..)

lemma exp_y : exp (y p z) = U p z ^ 100 := by
  rw [y, exp_log (start_pos ..), start, mul_comm, pow_mul, U]

structure Permit (p : ℕ) (L : ℝ) (m z : ℕ) : Prop where
  wide : 100 ≤ (m : ℝ)
  span : exp L ≤ T m
  band : y p z + L ≤ T m
  short : y p z ≤ T m
  small : T m ^ 2051 ≤ U p z
  le : z ≤ m

theorem permits (p : ℕ) [Fact p.Prime] (L : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ z ≤ m, m ≤ z^2 → Permit p L m z := by
  have hn : ∀ᶠ z : ℕ in atTop, (z : ℝ)^(2*(4*2051)) ≤ U p z := by
    filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt
      (2*(4*2051)) (p_one p)).eventually (ge_mem_nhds zero_lt_one)] with z hz
    exact (div_le_one U_pos).mp hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (N^2), ht.eventually (eventually_ge_atTop 100),
    T_top.eventually (eventually_ge_atTop (exp L)), ht.eventually (eventually_ge_atTop L),
    ht.eventually (eventually_ge_atTop (100 * log p))] with m hm hm' he hL hp z hz hz'
  have hy : y p z + m ≤ T m := calc
    _ ≤ m * (m : ℝ) + m := by
      rw [y, log_start]
      gcongr
    _ ≤ (m : ℝ)^4 := by
      have hs : (m : ℝ) ≤ (m : ℝ)^2 := by nlinarith only [hm']
      nlinarith only [hs, hm']
  refine ⟨hm', he, (add_le_add le_rfl hL).trans hy,
    (le_add_of_nonneg_right (Nat.cast_nonneg m)).trans hy, ?_, hz⟩
  refine le_trans ?_ (hN z (by nlinarith only [hm.trans hz']))
  rw [pow_mul, pow_mul, T]
  have : (m : ℝ) ≤ (z : ℝ)^2 := by exact_mod_cast hz'
  gcongr

namespace Permit

section Basic

omit [Fact p.Prime]
variable (h : Permit p L m z)
include h

lemma m_one : 1 ≤ (m : ℝ) := (by norm_num : (1 : ℝ) ≤ 100).trans h.wide

lemma toT : (m : ℝ) ≤ T m := le_self_pow₀ h.m_one (by decide)
lemma T_one : 1 ≤ T m := h.m_one.trans h.toT
lemma T_pos : 0 < T m := zero_lt_one.trans_le h.T_one

lemma slack {k : ℕ} (hk : k ≤ 2051) : T m ^ k ≤ U p z :=
  (pow_le_pow_right₀ h.T_one hk).trans h.small

lemma T_H : T m ≤ H m := le_self_pow₀ h.T_one (by decide)
lemma H_one : 1 ≤ H m := h.T_one.trans h.T_H
lemma H_pos : 0 < H m := zero_lt_one.trans_le h.H_one

lemma HH : H m ^ 2 ≤ U p z := by rw [H, ← pow_mul]; exact h.slack (by decide)

lemma H_U : H m ≤ U p z := h.slack (by decide)

lemma room : 100 * T m ^ 2 * H m ^ 2 ≤ U p z := by
  apply le_trans _ h.small
  have : 100 ≤ T m := h.wide.trans h.toT
  calc
    _ ≤ T m * T m ^ 2 * H m ^ 2 := by gcongr
    _ = _ := by rw [H, ← pow_mul, ← pow_succ', ← pow_add]

end Basic

variable (h : Permit p L m z)
include h

lemma H_exp : H m ≤ exp (T m) := calc
  _ ≤ U p z := h.H_U
  _ ≤ exp (y p z) := by rw [exp_y]; exact le_self_pow₀ U_one (by decide)
  _ ≤ _ := exp_le_exp.mpr h.short

lemma b_pos : 0 < b p m z := div_pos h.T_pos (pow_pos U_pos _)

lemma b_le : b p m z ≤ T m :=
  div_le_self h.T_pos.le (one_le_pow₀ U_one)

end Permit

/-- High-order range. -/
def Ordered (p m z : ℕ) (u : ℝ) : Prop :=
  U p z ^ 4 ≤ u ∧ u ≤ H m ^ 2 * U p z ^ 4

variable {u : ℝ}

lemma Ordered.one (hu : Ordered p m z u) : 1 ≤ u := (one_le_pow₀ U_one).trans hu.1

namespace Permit

variable (h : Permit p L m z) (hu : Ordered p m z u)
include h hu

lemma u_five : u ≤ U p z ^ 5 := by
  rw [pow_succ']
  exact hu.2.trans (mul_le_mul_of_nonneg_right h.HH (pow_nonneg U_pos.le _))

lemma u_short : u ≤ exp (T m) := by
  apply le_trans _ (exp_le_exp.mpr h.short)
  rw [exp_y]
  exact (h.u_five hu).trans (pow_le_pow_right₀ U_one (by decide))

lemma fits : T m ^ 1024 * u^3 ≤ exp (y p z) := calc
  _ ≤ U p z * (U p z ^ 5)^3 := by
    have := hu.one
    have := h.H_U
    change H m * _ ≤ _
    gcongr
    · exact U_pos.le
    · exact h.u_five hu
  _ ≤ _ := by rw [exp_y, ← pow_mul, ← pow_succ']; exact pow_le_pow_right₀ U_one (by decide)

lemma feedback : 100 * u * b p m z * exp (-y p z) ≤ tiny p z / T m := by
  rw [le_div_iff₀ h.T_pos]
  have := h.T_pos
  have := h.b_pos
  have hU : 0 < U p z := U_pos
  calc
    _ ≤ 100 * (H m ^ 2 * U p z ^ 4) * b p m z * exp (-y p z) * T m := by
      gcongr
      exact hu.2
    _ = 100 * T m ^ 2 * H m ^ 2 / U p z ^ 100 := by
      rw [exp_neg, exp_y, b]; field_simp
    _ ≤ U p z / U p z ^ 100 := by gcongr; exact h.room
    _ = _ := by rw [tiny]; field_simp

end Permit
end Whirl

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
