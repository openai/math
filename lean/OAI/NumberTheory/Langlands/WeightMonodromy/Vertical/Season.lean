module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Scene
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Deck
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Scales for unramified scenes

Use the same superpolynomial yardstick `E = exp(log² n)` for the tolerance and
the width. By scaling once here we work throughout in a box of volume 1.
The early log-radius `log^8 n` then leaves ample room; for the multi-test
strips we take a number of layers exponential in this early log-radius.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Incidence Real Filter

theorem early_nonneg (n) : 0 ≤ early n := by unfold early; positivity

theorem early_top : Tendsto early atTop atTop :=
  (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

structure Season (n : ℕ) : Prop where
  large : 2 ^ 100 ≤ (n : ℝ)
  log_big : 400 ≤ log n
  small : 10 * early n ≤ n

theorem eventually_season : ∀ᶠ n in atTop, Season n := by
  have h : ∀ᶠ t in atTop, (log t)^8 ≤ (1/10) * t := by
    filter_upwards [eventually_ge_atTop 0,
      (isLittleO_pow_log_id_atTop (n := 8)).bound (by norm_num : (0:ℝ) < 1/10)]
      with t ht hh
    exact (le_abs_self _).trans (by simpa [abs_of_nonneg ht] using hh)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2^100:ℝ)),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 400),
    tendsto_natCast_atTop_atTop.eventually h] with n hn hl hs
  exact ⟨hn, hl, by unfold early; linarith⟩


namespace Season

def E (n : ℕ) : ℝ := exp (log n ^ 2)
def Y (n : ℕ) : ℝ := exp (early n)
def scale (n : ℕ) : Scale :=
  ⟨(n:ℝ)^2, (E n ^ 4)⁻¹, E n ^ 4, (E n ^ 4)⁻¹⟩

def δ (n : ℕ) : ℝ := (E n ^ 2)⁻¹
def layers (n : ℕ) := ⌈Y n ^ 3⌉₊

theorem E_one (n) : 1 ≤ E n := one_le_exp (sq_nonneg _)
theorem E_pos (n) : 0 < E n := exp_pos _
theorem Y_one (n) : 1 ≤ Y n := one_le_exp (early_nonneg n)
theorem Y_pos (n) : 0 < Y n := exp_pos _

theorem vol (n) : (scale n).vol = 1 :=
  mul_inv_cancel₀ (pow_ne_zero 4 (E_pos n).ne')

theorem δ_pos (n) : 0 < δ n := inv_pos.mpr (pow_pos (E_pos _) _)
theorem δ_le (n) : δ n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (E_one n))

theorem layers_pos (n) : 0 < layers n := Nat.ceil_pos.mpr (pow_pos (Y_pos n) _)

variable {n : ℕ} (h : Season n)
include h

theorem n_big : 1000 ≤ (n:ℝ) := (by norm_num : (1000:ℝ) ≤ 2^100).trans h.large


theorem n_le : 2 * n ≤ (scale n).R := by
  change (2:ℝ) * n ≤ (n:ℝ)^2
  nlinarith [h.n_big]

theorem n_le' : (n:ℝ) ≤ (scale n).R := by linarith [h.n_le]

theorem R_one : 1 ≤ (scale n).R := by linarith [h.n_le', h.n_big]

theorem early_le : early n ≤ (n:ℝ) := by linarith [h.small]

theorem R_pow : (scale n).R ^ 200 ≤ E n := by
  have hn : 0 < (n:ℝ) := by linarith [h.n_big]
  change ((n:ℝ)^2)^200 ≤ exp _
  rw [← pow_mul, ← log_le_iff_le_exp (by positivity), log_pow]
  push_cast
  nlinarith [h.log_big]

theorem R_E : (scale n).R ≤ E n := (le_self_pow₀ h.R_one (by decide)).trans h.R_pow

theorem n_E : (n:ℝ) ≤ E n := h.n_le'.trans h.R_E
theorem E_big : 1000 ≤ E n := h.n_big.trans h.n_E

theorem E_Y : E n ^ 20 ≤ Y n := by
  rw [E, Y, ← exp_nat_mul, exp_le_exp, early]
  push_cast
  calc
    _ ≤ log n * log n ^ 2 := by gcongr; linarith [h.log_big]
    _ = log n ^ 3 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith [h.log_big]) (by decide)

theorem E_four : E n ^ 4 ≤ exp (scale n).R :=
  ((pow_le_pow_right₀ (E_one _) (by decide : 4 ≤ 20)).trans h.E_Y).trans
    (exp_le_exp.mpr (h.early_le.trans h.n_le'))


theorem valid : (scale n).Valid := by
  have h1 : 1 ≤ E n ^ 4 := one_le_pow₀ (E_one n)
  have hd : exp (-(scale n).R) ≤ (E n ^ 4)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (zero_lt_one.trans_le h1) h.E_four
  have hu : (E n ^ 4)⁻¹ ≤ E n ^ 4 := (inv_le_one_of_one_le₀ h1).trans h1
  refine ⟨h.large.trans h.n_le', hd, ?_, hd.trans hu, h.E_four, hd, hu.trans h.E_four⟩
  change (E n ^ 4)⁻¹ * _ ≤ _
  rw [inv_mul_le_iff₀ (zero_lt_one.trans_le h1), mul_one]
  exact (pow_le_pow_right₀ h.R_one (by decide : 5 ≤ 200)).trans
    (h.R_pow.trans (le_self_pow₀ (E_one _) (by decide)))

theorem fee : 112 * (scale n).ε ≤ δ n := by
  change 112 * (_ * (E n ^ 4)⁻¹) ≤ (E n ^ 2)⁻¹
  have := E_pos n
  field_simp
  exact (mul_le_mul (by linarith [h.E_big] : (112:ℝ) ≤ E n) h.R_pow
    (pow_nonneg (zero_le_one.trans h.R_one) _) this.le).trans (by rw [sq])

theorem err_lower : 3 * δ n ≤ err n := by
  rw [err, δ, exp_neg, ← E]
  have := E_pos n
  field_simp
  linarith [h.E_big]

theorem window_early : early n ∈ window n := ⟨le_rfl, h.early_le⟩

theorem window_plus {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ early n / 2) :
    early n + a ∈ window n :=
  ⟨le_add_of_nonneg_right ha, by linarith [h.small]⟩

theorem window_far : 10 * early n ∈ window n :=
  ⟨by linarith [early_nonneg n], h.small⟩

section Mesh

variable {G L K : Type} [Group G] [Group L] [Group K] [Finite L] [Finite K]
  (d : Deck G L K)

abbrev low (d : Deck G L K) (n : ℕ) (g : G) :=
  d.mesh (scale n).R 1 0 g

abbrev high (d : Deck G L K) (n : ℕ) (s y : ℝ) (g : G) :=
  d.mesh (scale n).R s y g

omit h [Finite K] in
theorem vert (g : G) : (low d n g).vert =
    (1 - (exp 1)⁻¹) * (Nat.card K : ℝ)⁻¹ := by
  simp [Side.vert, Seg.cost, low, exp_neg]

variable (hk : (Nat.card K : ℝ) ≤ n)
include hk

omit h hk in
private theorem inv_cost : (1 - (exp 1)⁻¹)⁻¹ ≤ 2 := by
  have : (exp 1)⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 1])
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

omit [Finite K] in
theorem fit_low (g : G) : (scale n).Low (low d n g).toSide := by
  have hgood : (low d n g).Good := d.good zero_lt_one
  have hr : 3 ≤ (scale n).R := by linarith [h.n_le', h.n_big]
  refine ⟨hgood.toGood, by simp only [low, Deck.lo]; linarith,
    by simp only [low, Deck.hi]; linarith, ?_, ?_⟩
  · simpa only [low, Deck.span] using exp_one_lt_three.le.trans hr
  rw [vol]; simp only [low, Deck.hi, neg_zero, exp_zero, mul_one]
  have hinv : (low d n g).vert⁻¹ ≤ E n := by
    rw [vert, mul_inv, inv_inv]
    exact (mul_le_mul inv_cost hk (by positivity) (by norm_num)).trans (h.n_le.trans h.R_E)
  have hd : 0 < (scale n).d := inv_pos.mpr (pow_pos (E_pos _) _)
  have ho : (low d n g).lowOrd (scale n).d ≤ (scale n).d * E n := by
    rw [Side.lowOrd, div_eq_mul_inv]
    gcongr
  refine (pow_le_pow_left₀ (hgood.lowOrd_pos hd).le ho 2).trans ?_
  change ((E n ^ 4)⁻¹ * E n)^2 ≤ (E n ^ 4)⁻¹
  have := E_pos n
  field_simp
  exact one_le_pow₀ (E_one _)


def Span (n : ℕ) (s : ℝ) : Prop := s ∈ Set.Icc (1/2) (early n / 2)

variable {s : ℝ} (hs : Span n s)
include hs

omit h hk in
theorem Span.pos : 0 < s := (by norm_num : (0:ℝ) < 1/2).trans_le hs.1

theorem order_band (y : ℝ) (g : G) :
    (high d n s y g).highOrd (scale n).H ∈ Set.Icc (E n ^ 3) (E n ^ 5) := by
  have hp : (1:ℝ) ≤ Nat.card K := by exact_mod_cast Nat.card_pos (α := K)
  have he := E_pos n
  have hupper : s ≤ E n := (hs.2.trans (half_le_self (early_nonneg n))).trans
    (h.early_le.trans h.n_E)
  rw [Side.highOrd, high, Deck.horiz, div_div_eq_mul_div]
  change E n ^ 4 * _ / s ∈ _
  constructor
  · rw [le_div_iff₀ hs.pos]
    calc
      _ ≤ E n ^ 3 * E n := by gcongr
      _ ≤ _ := by rw [← pow_succ]; exact le_mul_of_one_le_right (by positivity) hp
  · rw [div_le_iff₀ hs.pos, show 5 = 4 + 1 from rfl, pow_succ _ 4, mul_assoc]
    gcongr
    calc
      _ ≤ E n * (1/2) := by linarith [h.n_le.trans h.R_E]
      _ ≤ E n * s := by gcongr; exact hs.1

theorem fit_high {y} (hy : y ∈ window n) (g : G) :
    (scale n).High (high d n s y g).toSide := by
  have hs' : s ≤ n := (hs.2.trans (half_le_self (early_nonneg n))).trans h.early_le
  have hy' : 0 ≤ y := (early_nonneg n).trans hy.1
  refine ⟨(d.good hs.pos).toGood, ?_, ?_, ?_⟩
  · simp only [high, Deck.lo]
    linarith [hy.2, h.n_le]
  · simp only [high, Deck.hi]; linarith [h.R_one]
  · obtain ⟨hl, hu⟩ := h.order_band d hk hs y g
    rw [vol, mul_one, show (high d n s y g).I.hi = -y from d.hi .., exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    change _ ≤ (E n ^ 4)⁻¹ * _
    have := E_pos n
    rw [← mul_le_mul_iff_right₀ (pow_pos this 4), ← mul_assoc (E n ^ 4),
      mul_inv_cancel₀ (by positivity), one_mul]
    calc
      _ ≤ E n ^ 4 * (E n ^ 5) ^ 2 := by
        have hp := le_trans (pow_nonneg this.le _) hl
        gcongr
      _ = E n ^ 14 := by ring
      _ ≤ E n ^ 20 := pow_le_pow_right₀ (E_one _) (by decide)
      _ ≤ _ := h.E_Y.trans (exp_le_exp.mpr hy.1)

end Mesh

/-- Layer count sufficient to grade the near-side slide. -/
theorem thin {u L w d : ℝ} (hu : -(2*early n) ≤ u) (hL : 1/2 ≤ L)
    (hw : E n ^ 3 ≤ w) (hd : d ≤ 1) :
    (layers n : ℝ)⁻¹ * d ≤ δ n * w * (exp u * L) := by
  have hy := Y_pos n
  have he := E_pos n
  have hw' : 2 ≤ δ n * w := by
    rw [δ, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc
      _ ≤ E n * E n ^ 2 := by gcongr; linarith [h.E_big]
      _ ≤ _ := by rwa [← pow_succ']
  calc
    _ ≤ (layers n : ℝ)⁻¹ := mul_le_of_le_one_right (by positivity) hd
    _ ≤ (Y n ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) ((pow_le_pow_right₀ (Y_one n)
        (by decide : 2 ≤ 3)).trans (Nat.le_ceil _))
    _ = 2 * (exp (-(2*early n)) * (1/2)) := by rw [Y, exp_neg, two_mul (early n), exp_add]; ring
    _ ≤ _ := by gcongr

omit h in
theorem layers_le : (layers n : ℝ) ≤ 2 * Y n ^ 3 := by
  have hy := Y_pos n
  have : 1 ≤ Y n ^ 3 := one_le_pow₀ (Y_one _)
  unfold layers
  linarith [Nat.ceil_lt_add_one (show 0 ≤ Y n ^ 3 by positivity)]

/-- Anchor realignment cost still small after summing over all layers. -/
theorem anchor_fee {w} (hw : 0 ≤ w) (hu : w ≤ E n ^ 5) :
    56 * ((layers n : ℝ) * ((scale n).R ^ 52 * w ^ 2 * exp (-(10*early n)))) ≤ δ n := by
  have he := E_pos n
  have hy := Y_pos n
  have hR : (scale n).R ^ 52 ≤ E n :=
    (pow_le_pow_right₀ h.R_one (by decide : 52 ≤ 200)).trans h.R_pow
  have hexp : exp (10 * early n) = Y n ^ 10 := by
    rw [Y, ← exp_nat_mul]; norm_num
  rw [exp_neg, hexp, δ]
  calc
    _ ≤ 56 * ((2 * Y n ^ 3) * (E n * (E n ^ 5)^2 * (Y n ^ 10)⁻¹)) := by
      have hr := zero_le_one.trans h.R_one
      gcongr
      exact layers_le
    _ ≤ _ := by
      field_simp
      calc
        _ ≤ E n ^ 14 := by
          rw [show E n ^ 14 = E n * E n ^ 13 by ring]
          gcongr
          linarith [h.E_big]
        _ ≤ Y n := (pow_le_pow_right₀ (E_one n) (by decide : 14 ≤ 20)).trans h.E_Y
        _ ≤ _ := le_self_pow₀ (Y_one _) (by decide)

end Season
end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
