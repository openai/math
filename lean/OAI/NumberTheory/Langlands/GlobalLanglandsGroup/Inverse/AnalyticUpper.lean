module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Vertical
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Reflection
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Match
import OAI.Analysis.Langlands.LaplaceGrowth

/-!
# Proof of AnalyticUpper

Combine individual reflection and scalar Plancherel.
-/

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open Analysis.Langlands

noncomputable section

open MeasureTheory Filter Set
open scoped Real ENNReal

def line (r t : ℝ) : ℂ := r + (↑(2 * π * t) : ℂ) * Complex.I

lemma pl {f : ℝ → ℂ} {A : Mer} {a r : ℝ}
    (hf : Continuous f) (hA : On (Ici a) A)
    (hi : ∀ᶠ z in comap Complex.re atTop,
      Integrable (fun x => f x * Complex.exp (z * x)) ∧
      (∫ x, f x * Complex.exp (z * x)) = A z)
    (hr : a < r) :
    energy f (2 * r) = ∫⁻ t, ‖A (line r t)‖ₑ ^ 2 := by
  obtain ⟨b, hb, hi⟩ := ((eventually_gt_atTop r).and (eventually_comap.mp hi)).exists
  refine plancherel_poly hf (right_mem_Icc.mpr (hr.trans hb).le)
    (fun z hz => ⟨(hi z hz).1, (hi z hz).2.symm⟩) ?_ ?_ ⟨hr, hb⟩
  · exact fun z hz => (Mer.mem_Reg.mp (hA.reg z hz.1)).differentiableAt.differentiableWithinAt
  · obtain ⟨k, hk⟩ := hA.poly a b
    obtain ⟨T, hT⟩ := eventually_verticalEnd.mp hk
    exact ⟨k, T, fun z hz ht => (hT z ⟨hz.1, hz⟩ ht).2⟩

/-- Vanishing case (e.g., globally nongeneric). -/
public lemma energy_zero_of_laplace {f : ℝ → ℂ} (hf : Continuous f)
    (hi : ∀ᶠ z in comap Complex.re atTop,
      Integrable (fun x => f x * Complex.exp (z * x)) ∧
      (∫ x, f x * Complex.exp (z * x)) = 0)
    (a : ℝ) : energy f a = 0 := by
  simpa [show 2 * (a / 2)=a by ring] using pl hf (on_const 0) hi (show a / 2 - 1 < a / 2 from by linarith)

variable {F : Type} [Field F] [NumberField F]
variable {ι : Type} [Fintype ι]
variable {X Y : Side F ι} {S T : Finset (FinPlace F)} {e : Place F → MerUnits}
variable {b C : ℝ} {n : ℕ}

lemma Match.prod_J (h : Match S T X Y e) (z : ℂ) :
    (∏ v ∈ places T, ‖Y.J v (1 - z)‖) =
      (∏ i, (X.D i).conductor ^ ((1 : ℝ) / 2 - (z + (X.t i : ℂ)).re)) *
        ∏ v ∈ places T, ‖X.J v z‖ := by
  rw [← h.total, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Mer.reflect_apply, h.fe, Mer.mul_apply_left, norm_mul, MerUnits.val_apply]
  exact (MerUnits.ord_eq_zero_iff ..).mp (h.e_ord v z)

lemma Match.bound (h : Match S T X Y e)
    (hb : 0 < b) (hc : 1 ≤ C) (hn : Fintype.card ι ≤ n) (ht : ∀ i, |X.t i| < 1 / 2)
    (hx : X.Regular S univ) (hy : Y.Regular S rhs)
    (hf : ∀ i, Far (X.D i) b C)
    (c z : ℂ) (hz : z.re = 1 / 2 - b) :
    ‖X.A T c z‖ ≤ C ^ n * ‖Y.A T c (1 - z)‖ := by
  let k (i) := (X.D i).conductor ^ ((1 : ℝ) / 2 - (z + (X.t i : ℂ)).re)
  have hv (i) :
      0 ≤ (full (X.D i)).ord (z + X.t i) ∧
      0 ≤ (full (Y.D i)).ord (1 - z + Y.t i) ∧
      ‖full (X.D i) (z + X.t i)‖ ≤ C * ‖full (Y.D i) (1 - z + Y.t i)‖ * k i := by
    rw [h.data, h.shift, Complex.ofReal_neg, ← sub_eq_add_neg, sub_sub]
    obtain ⟨h1, h2⟩ := abs_lt.mp (ht i)
    exact hf i _ (by simp; linarith) (by simp; linarith)
  have hz' : (1 - z).re ∈ rhs := by change 1 / 2 ≤ 1 - z.re; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hn) (norm_nonneg _))
  rw [Side.A_apply _ (fun i => (hv i).1) (fun v => hx.reg v _ trivial),
      Side.A_apply _ (fun i => (hv i).2.1) (fun v => hy.reg v _ hz')]
  simp only [norm_mul, norm_prod]
  have hp := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _) (fun i _ => (hv i).2.2)
  rw [h.prod_J]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg _)) ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  apply le_of_eq
  unfold k
  ac_rfl

lemma Match.upper (h : Match S T X Y e) {f f' : ℝ → ℂ} {c : ℂ}
    (hr : GammaRatio) (hb : 0 < b) (hc : 1 ≤ C)
    (hn : Fintype.card ι ≤ n) (ht : ∀ i, |X.t i| < 1 / 2)
    (hg : ∀ i, Good S (X.D i)) (hf : ∀ i, Far (X.D i) b C)
    (hu : IsUnfolded f c X.Z) (hu' : IsUnfolded f' c Y.Z) :
    energy f (1 - 2 * b) ≤ ENNReal.ofReal (C ^ n) ^ 2 * energy f' (1 + 2 * b) := by
  obtain ⟨hx, hy⟩ := h.regular hr hg
  rw [show 1 - 2 * b = 2 * (1 / 2 - b) by ring, show 1 + 2 * b = 2 * (1 / 2 + b) by ring]
  rw [pl hu.continuous ((hx.on h.subset c).mono (subset_univ (Ici (-b))))
      (hx.laplace Filter.univ_mem (fun v hv => (h.plain v hv).1) hu) (by linarith),
    pl hu'.continuous (hy.on h.subset c)
      (hy.laplace (mem_atTop _) h.dual_plain hu') (by linarith)]
  conv => rhs; rhs; rw [← lintegral_neg_eq_self]
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun t => ?_
  rw [show line (1 / 2 + b) (-t) = 1 - line (1 / 2 - b) t by unfold line; push_cast; ring, ← mul_pow]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h.bound hb hc hn ht hx hy hf _ _ (by simp [line]))

public theorem analyticUpper_of_gamma (hr : GammaRatio) : AnalyticUpper := by
  intro F _ _ S n B
  filter_upwards [eventually_gt_atTop 0, eventually_far S B] with b hb hfar
  obtain ⟨C, hc, hfar⟩ := hfar
  refine ⟨ENNReal.ofReal (C ^ n) ^ 2, ENNReal.pow_ne_top ENNReal.ofReal_ne_top, ?_⟩
  intro ι _ D E t γ ε Z Z' η c f f' hn ht hd hm hp he h hu hu'
  let X : Side F ι := ⟨D, t, Z⟩
  let Y : Side F ι := ⟨fun i => (D i).bar, -t, Z'⟩
  obtain ⟨T, e, hxy⟩ := h.match_pair (X := X) (Y := Y) he (fun _ => rfl) (fun _ => rfl)
  exact hxy.upper hr hb hc hn ht (fun i => (hm i).good (hp i))
    (fun i => hfar _ _ (hd i) (hm i) (hp i)) hu hu'

end
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
