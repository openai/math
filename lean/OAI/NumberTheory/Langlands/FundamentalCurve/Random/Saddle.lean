module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Exchange
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import Mathlib.Data.EReal.Inv

/-!
# Applying finite random estimate at a strike
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Finset Function Filter Topology
open scoped RankMetric NNReal

variable {ι L : Type} [Fintype ι] (θ : ι → ℝ≥0)
  [CompleteLattice L] [Ranked L] [CutOK L]

lemma card_charge (n) :
    (Fintype.card (Charge θ n) : ℝ) ≤ load θ * n^2 := by
  unfold Charge load
  rw [Fintype.card_sigma, sum_mul, Nat.cast_sum]
  simp only [Fintype.card_fin]
  exact sum_le_sum fun _ _ ↦ Nat.floor_le (by positivity)

variable (F : ι → L) (t : ℝ)

def listPins (n) (j : Charge θ n) : L := F j.1

def debit (a : L) : ℝ := t * rk a - ∑ i, (θ i : ℝ) * rk (a ⊓ F i)

lemma dust (n : ℕ) (a : L) :
    (n : ℝ)^2 * debit θ F t a + score (listPins θ F n) a +
      (target θ t n - Fintype.card (Charge θ n)) * rk a ∈
      Set.Icc 0 ((Fintype.card ι : ℝ) * rk (⊤ : L)) := by
  let w (i) := (θ i : ℝ) * (n : ℝ)^2
  suffices eq : (n : ℝ)^2 * debit θ F t a + score (listPins θ F n) a +
      (target θ t n - Fintype.card (Charge θ n)) * rk a =
      ∑ i, (w i - ⌊w i⌋₊) * gap a (F i) by
    rw [eq]
    constructor
    · exact sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr
        (Nat.floor_le (by unfold w; positivity))) (gap_nonneg ..)
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i _ ↦ ?_
    exact (mul_le_of_le_one_left (gap_nonneg ..)
      (by linarith [Nat.lt_floor_add_one (w i)])).trans
      ((sub_le_self _ (rk_nonneg _)).trans (rk_mono le_top))
  unfold debit target load score
  rw [Fintype.sum_sigma, Fintype.card_sigma, Nat.cast_sum]
  simp only [listPins, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- expand RHS to sums
  simp only [gap, w, sub_mul, mul_sub, sum_sub_distrib, mul_sum, sum_mul]
  ring_nf

variable (D : Degree L)

lemma debit_net (a : L) :
    D a = (D + tilt θ F).net t a + ↑(debit θ F t a) := by
  rw [Degree.net, Degree.add_apply, tilt_apply, sub_eq_add_neg,
    add_assoc, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add]
  unfold debit
  ring_nf; simp

variable {T : Type} [AddCommGroup T]

namespace Instrument

/-- Rank sandwich at an optimizer and center twist. -/
structure Saddle {K : Type} (I : Instrument T L K)
    (Y : T → L) (τ r e : ℝ) (a : L) : Prop where
  good : I.Good
  lower (h) : r + (I.wt h - τ) * rk a ≤ I.mass h (fun x ↦ Y x ⊓ a)
  upper : I.mass (I.center ⌊τ⌋) Y ≤ r + e

variable {D} {K : Type} {I : Instrument T L K}

omit [AddCommGroup T] in
lemma strike_bound {n : ℕ} (scale : I.degree = ((n : ℝ≥0)^2) • D)
    (ℓ : ℕ) (a : L) :
    I.degree a ≤ ↑(
      ((n : ℝ)^2 * (D + tilt θ F).profit t +
        (3 * ℓ + Fintype.card ι : ℝ) * rk (⊤ : L)) -
      score (listPins θ F n) a -
      (⌊target θ t n⌋ + 3 * (ℓ : ℝ) - Fintype.card (Charge θ n)) * rk a : ℝ) := by
  rw [scale, Degree.smul_apply, debit_net θ F t]
  have h := add_le_add ((D + tilt θ F).net_le_profit t a)
    (le_refl (↑(debit θ F t a) : EReal))
  refine (mul_le_mul_of_nonneg_left h
    (show (0 : EReal) ≤ ↑(((n : ℝ≥0)^2 : ℝ≥0) : ℝ) from EReal.coe_nonneg.mpr (by positivity))).trans ?_
  rw [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff,
    NNReal.coe_pow, NNReal.coe_natCast]
  linarith only [(dust θ F t n a).2,
    mul_le_mul_of_nonneg_right (Int.floor_le (target θ t n)) (rk_nonneg a),
    mul_le_mul_of_nonneg_left (rk_mono (show a ≤ ⊤ from le_top)) (Nat.cast_nonneg (α:=ℝ) ℓ)]

variable [Infinite T]

lemma Good.strike_lower {n : ℕ} (good : I.Good) (scale : I.degree = ((n : ℝ≥0)^2) • D)
    {a : L} (ha : (D + tilt θ F).net t a = (D + tilt θ F).profit t)
    {σ : Charge θ n → T} (inj : Injective σ) (h) :
    (n : ℝ)^2 * (D + tilt θ F).profit t + (I.wt h - target θ t n) * rk a ≤
      I.mass h (fun x ↦ pins (listPins θ F n) σ x ⊓ a) := by
  have b := good.mass_lower (listPins θ F n) inj h a
  rw [scale, Degree.smul_apply, debit_net θ F t, ha,
    ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff,
    NNReal.coe_pow, NNReal.coe_natCast] at b
  linarith only [b, (dust θ F t n a).1]


end Instrument

lemma grows {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^2 * ε :=
  ((Tendsto.atTop_mul_const hε)
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)).eventually
    (eventually_ge_atTop _)

variable [Infinite T] [Fact (IsAddTorsion T)] [DecidableEq ι]
  {D} {H : ℕ → Type} {I : (n : ℕ) → Instrument T L (H n)}

namespace Probes
variable (ok : Probes I D)
include ok

lemma mean_strike {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ s in atTop,
        (I n).mean (listPins θ F n) ((I n).center ⌊target θ t n⌋) s ≤
        (n : ℝ)^2 * (D + tilt θ F).profit t + (n : ℝ)^2 * ε := by
  let V := rk (⊤ : L)
  obtain ⟨ℓ, hℓ, hloss⟩ : ∃ ℓ : ℕ, 0 < ℓ ∧ load θ * V / ℓ ≤ ε / 2 :=
    ((eventually_gt_atTop 0).and
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (ge_mem_nhds (half_pos hε)))).exists
  filter_upwards [ok.eventually_good, ok.eventually_degree,
    grows (half_pos hε) ((3 * ℓ + Fintype.card ι : ℝ) * V + 1)] with n good scale large
  have b := Instrument.strike_bound θ F t scale ℓ
  rw [← good.wt_center ⌊target θ t n⌋] at b
  filter_upwards [good.mean_le _ _ hℓ b zero_lt_one] with s hs
  have loss : Fintype.card (Charge θ n) * V / ℓ ≤ (n : ℝ)^2 * (ε / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hloss (sq_nonneg _))
    rw [← mul_div_assoc, ← mul_assoc, mul_comm _ (load θ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (card_charge θ n) (rk_nonneg _)) (by positivity)
  refine hs.trans ?_
  dsimp [V] at *
  linarith only [loss, large]

lemma likely_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : Draw T θ in likely T θ,
      (I d.n).mass ((I d.n).center ⌊target θ t d.n⌋) (d.pin F) ≤
      (d.n : ℝ)^2 * (D + tilt θ F).profit t + (d.n : ℝ)^2 * ε := by
  intro k
  filter_upwards [ok.eventually_good, ok.mean_strike θ F t (half_pos hε),
    tail (D:=load θ) (c:=rk (⊤ : L)) (half_pos hε) k] with n good hm ht
  filter_upwards [hm] with s hs
  let f (σ : Charge θ n → batch s) :=
    (I n).mass ((I n).center ⌊target θ t n⌋) (pins (listPins θ F n) (toss σ))
  have diff : ∀ (j : Charge θ n) σ ρ, (∀ i, i ≠ j → σ i = ρ i) →
      f σ - f ρ ≤ rk (⊤ : L) :=
    fun j _ _ e ↦ good.mass_change _ _ j fun i hij ↦ congrArg Subtype.val (e i hij)
  refine le_trans ?_ (ht (card_charge θ n) f diff)
  refine mul_le_mul_of_nonneg_left (fail_imp fun σ h ↦ h.trans ?_) (by positivity)
  refine (add_le_add_left hs _).trans ?_
  linarith only

lemma saddle {a : L} (ha : (D + tilt θ F).net t a = (D + tilt θ F).profit t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : Draw T θ in likely T θ, (I d.n).Saddle (d.pin F)
      (target θ t d.n) ((d.n : ℝ)^2 * (D + tilt θ F).profit t) ((d.n : ℝ)^2 * ε) a := by
  filter_upwards [likely_atTop.eventually (ok.eventually_good.and ok.eventually_degree),
    likely_inj, ok.likely_upper θ F t hε] with d ok inj upper
  exact ⟨ok.1, ok.1.strike_lower θ F t ok.2 ha inj, upper⟩
