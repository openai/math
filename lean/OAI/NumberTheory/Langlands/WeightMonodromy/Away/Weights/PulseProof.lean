module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Echo
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Pulse
public import OAI.Combinatorics.Langlands.DigitLoss
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Rate
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Song
import OAI.ArithmeticGeometry.Langlands.Word.Card

/-!
# Pulse theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open NumberField Real Filter
open scoped Topology
open Song

private def scale (k : ℕ) : ℝ := log k

private lemma scale_large : Tendsto scale atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma number : Rate atTop scale (fun k => (k : ℝ)) 1 := by
  apply (Rate.exp_lin scale_large 1 0).congr _ rfl
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [one_mul, add_zero, scale, exp_log (by positivity)]

/-- Exponentials in k dominate powers of k. -/
private lemma exponential_dom {f : ℕ → ℝ} {a : ℝ} (h : Rate atTop scale f a) :
    ∀ᶠ k in atTop, f k ≤ 2 ^ k := by
  have hs : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have h₁ : Rate atTop (fun k : ℕ => (k : ℝ)) f 0 := by
    have t := h.tendsto.mul (Rate.scale hs).tendsto
    rw [mul_zero] at t
    refine ⟨hs, h.pos, t.congr' ?_⟩
    filter_upwards [scale_large.eventually (eventually_gt_atTop 0)] with k hk
    exact div_mul_div_cancel₀ hk.ne'
  have h₂ := Rate.pow_ceil hs zero_le_one (show (1 : ℝ) ≤ 2 by norm_num)
  simp only [one_mul, Nat.ceil_natCast, mul_one] at h₂
  exact h₁.le h₂ (log_pos (by norm_num))

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private lemma payload (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (I : Type) [Fintype I] {A : ℝ} (ha : 0 < A) :
    ∃ p, Rate atTop scale
      (fun k => (Nat.card (Lift.Mat K ⌈A * scale k⌉₊ I) : ℝ)) p := by
  have h := Rate.pow_ceil scale_large ha.le
    (show (1 : ℝ) ≤ (resChar K).val by exact_mod_cast (resChar K).prop.one_lt.le)
  refine ⟨_, (((h.pow (absDegree K)).pow (Nat.card I)).pow (Nat.card I)).congr
    (.of_forall fun k => ?_) rfl⟩
  simp only [Lift.Mat, Nat.card_fun, Nat.card_eq_fintype_card, Word.card,
    Nat.cast_pow, pow_mul]

private lemma ready (c : Codec E K) {d r : ℕ} (s : Shift d r)
    (I : Type) [Fintype I] (h : ℕ) {D : ℝ} (hd : 0 < D) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ A > 0, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop, ∃ b, Ready c I s D h n k ⌈A * log k⌉₊ b ε := by
  have grow (g : ℝ) (g₀ : ℝ) :
      ∃ R : ℝ, g₀ < R ∧ g < log c.base * R :=
    ((eventually_gt_atTop g₀).and ((tendsto_id.const_mul_atTop
      (log_pos c.one_lt_base)).eventually (eventually_gt_atTop g))).exists
  obtain ⟨B, bp, be⟩ := grow (h + h + 12) 0
  obtain ⟨A, ab, ae⟩ := grow (h + log c.base * B + 12) B
  have ap := bp.trans ab
  obtain ⟨p, rate⟩ := payload K I ap
  obtain ⟨n, n2, ng⟩ : ∃ n : ℕ, 2 ≤ n ∧ 1 + (1 + p) < (n : ℝ) / 2 :=
    ((eventually_ge_atTop 2).and
      ((tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)).eventually
        (eventually_gt_atTop _))).exists
  refine ⟨n, n2, A, ap, fun ε he => ?_⟩
  have wa := Rate.pow_ceil scale_large ap.le c.one_lt_base.le
  have wb := Rate.pow_ceil scale_large bp.le c.one_lt_base.le
  have wt := (Rate.const scale_large zero_lt_one).div (number.pow 12)
  have sz := (number.mul (number.mul rate)).tendsto.eventually (gt_mem_nhds ng)
  have wsmall : Tendsto (fun k : ℕ => weight s * (2 / k)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul (weight s)
  have nsmall : Tendsto (fun k : ℕ => Cruise.noise (n * (d + 1)) / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 2, scale_large.eventually (eventually_gt_atTop 0),
    sz, exponential_dom (number.mul rate),
    nsmall.eventually (ge_mem_nhds he),
    wsmall.eventually (ge_mem_nhds (show 0 < D⁻¹ / 2 by positivity)),
    Rounding.mild_eventually (Lift.payCost c I) he,
    Rounding.loud_eventually (d + 1) (loudCost s c I) (floorSlope s D) he,
    ((number.pow h).mul (number.pow h)).le (wt.mul wb) (by push_cast; linarith only [be]),
    ((number.pow h).mul (wb.cmul c.C_pos)).le (wt.mul wa) (by push_cast; linarith only [ae])]
      with k hk hs hsz room noise small mild loud tip mid
  have : NeZero k := ⟨by omega⟩
  exact ⟨_, hk, Nat.ceil_mono (mul_le_mul_of_nonneg_right ab.le hs.le),
    mid, tip, mild, loud, small, room, noise, by
      simpa only [scale, Nat.card_prod, show Nat.card (ZMod k) = k from
        Nat.card_eq_fintype_card.trans (ZMod.card k), Nat.cast_mul]
        using ((div_lt_iff₀ hs).mp hsz).le⟩

theorem pulse_proof (echoThm : EchoTheorem) (matching : SparseMatching)
    (walk : RankMotion.WalkTheorem) : PulseTheorem := by
  intro E _ _ _ K _ _ _ c σ d r s I _ h D hd
  obtain ⟨n, hn, A, ha, build⟩ := ready c s I h hd
  obtain ⟨ε, he, avoid⟩ := echoThm n d
  refine ⟨n, hn, ε, he, A, ha, ?_⟩
  filter_upwards [build ε he] with k hk
  obtain ⟨b, ok⟩ := hk
  obtain ⟨req, no⟩ := avoid k _ ((by decide : 1 < 2).trans ok.large) ok.size
  refine ⟨req, ?_⟩
  intro C _ _ X panel len V _ Z rows hv κ pulse
  obtain ⟨t, h⟩ := Song.echo rows matching walk hd ok Z pulse
  exact no panel len Z hv t h

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
