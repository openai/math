module
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sway
import OAI.NumberTheory.Langlands.Degree.HNMean

/-! From residual energy to calls. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Probability.Langlands
open scoped NNReal
set_option autoImplicit false

variable [Degree.EnergyAPI.{0}]
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {D : Degree L} {x y : L} {t r b e : ℝ}

open MeasureTheory

lemma RMS.centered (h : RMS D t r b e) :
    (D + Degree.flat (-t)).energy.toReal = e := by
  rw [(D.ef.add_flat (-t) h.finite).2,h.mass,← h.error]
  ring

lemma Sway.error_nonneg (h : Sway D x y t r b e) : 0 ≤ e := by
  obtain ⟨_,_,_,m⟩ := h
  rw [← m.centered]
  exact ENNReal.toReal_nonneg

omit [Degree.EnergyAPI] in
private lemma young {c : ℝ} (hc : 0 < c) (hd : D.hn.L2) :
    D.profit 0 ≤ D.energy.toReal / c + c * rk (⊤ : L) := by
  have hi := D.hn_l1
  rw [D.profit_eq_callPayoff, callPayoff,D.energy_real,← integral_div,
    ← D.hn.law_real_univ,mul_comm c,← smul_eq_mul,← integral_const,
    ← integral_add (hd.div_const _) (integrable_const _)]
  apply integral_mono ((hi.sub (integrable_const _)).sup (integrable_const _))
    ((hd.div_const _).add (integrable_const _))
  intro a
  change max (a-0) 0 ≤ a^2/c+c
  exact max_le (by rw [sub_zero,← sub_le_iff_le_add,le_div_iff₀ hc]
                   nlinarith [sq_nonneg (a-c)]) (by positivity)

lemma RMS.call (h : RMS D t r b e) {c w δ : ℝ} (hc : 0 < c)
    (hw : |t-w| ≤ δ) : D.profit w ≤ e/c + (c+δ)*r := by
  have h1 : D.profit t ≤ e/c + c*r := by
    rw [← h.centered,← h.mass]
    refine le_trans ?_ (young hc (D.ef.add_flat _ h.finite).1)
    apply D.profit_le; intro z
    rw [D.net_eq,← Degree.net_zero (D + Degree.flat (-t))]
    exact Degree.net_le_profit ..
  have h2 := (neg_le_abs _).trans ((D.abs_profit_sub_le t w).trans
    (mul_le_mul_of_nonneg_right hw (rk_nonneg _)))
  rw [h.mass] at h2
  linarith

/-- Invoice at market strike on a cell. -/
noncomputable def invoice (D : Degree L) (x y : L) (w : ℝ) : ℝ := by
  classical
  exact if h : x ≤ y then (D.slice' h).profit w else 0

lemma Sway.invoice_ok (h : Sway D x y t r b e) {c w δ : ℝ} (hc : 0 < c)
    (hw : |t-w| ≤ δ) :
    0 ≤ invoice D x y w ∧ invoice D x y w ≤ e/c + (c+δ)*r ∧
    D x ≠ ⊥ ∧ ∀ z, x ≤ z → z ≤ y →
    D z ≤ D x + ↑(invoice D x y w + w*(rk z-rk x) : ℝ) := by
  obtain ⟨l,hx,hy,m⟩ := h
  rw [invoice,dite_eq_left l,D.slice'_eq _ hx hy]
  refine ⟨Degree.profit_nonneg ..,m.call hc hw,hx,fun z hz hz' => ?_⟩
  have hle := (D.slice l hx hy).net_le_profit w ⟨z,hz,hz'⟩
  rw [Degree.net,Degree.slice_apply,RankIcc.rk_eq] at hle
  by_cases p : D z = ⊥
  · rw [p]; exact bot_le
  erw [← D.coe_of_ne_bot p, ← D.coe_of_ne_bot hx] at hle ⊢
  rw [← EReal.coe_sub,← EReal.coe_sub,EReal.coe_le_coe_iff] at hle
  rw [← EReal.coe_add,EReal.coe_le_coe_iff]
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
