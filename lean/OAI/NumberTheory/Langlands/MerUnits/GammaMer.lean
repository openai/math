module

public import OAI.NumberTheory.Langlands.MerVertical
public import OAI.NumberTheory.Langlands.MerUnits.Order
public import OAI.NumberTheory.Langlands.MerUnits.Gamma
import OAI.NumberTheory.Langlands.VerticalLemmas
import OAI.NumberTheory.Langlands.GammaGrowth

/-!
# Vertical exponential rate of gamma
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.MerUnits

open Set Filter
open scoped Real

/-- Vertical exponential rate `c` up to polynomial factors, on every vertical strip. -/
def VerticalRate (f : MerUnits) (c : ℝ) : Prop :=
  ∀ a b : ℝ, ∃ C > (0:ℝ), ∀ᶠ z in verticalEnd (Icc a b),
    f z ≠ 0 ∧ |Real.log ‖f z‖ - c * abs z.im| ≤ C * Real.log |z.im|

variable {f g : MerUnits} {c d : ℝ}

lemma VerticalRate.mul (hf : f.VerticalRate c) (hg : g.VerticalRate d) :
    (f*g).VerticalRate (c+d) := by
  intro a b
  obtain ⟨C,hC,h⟩ := hf a b
  obtain ⟨D,hD,h'⟩ := hg a b
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h,h'] with z h₁ h₂
  rw [mul_apply_left h₁.1, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h₁.1)
    (norm_ne_zero_iff.mpr h₂.1)]
  refine ⟨mul_ne_zero h₁.1 h₂.1, ?_⟩
  rw [add_mul, add_sub_add_comm, add_mul]
  exact (abs_add_le ..).trans (add_le_add h₁.2 h₂.2)

lemma VerticalRate.inv (hf : f.VerticalRate c) : f⁻¹.VerticalRate (-c) := by
  intro a b
  obtain ⟨C,hC,h⟩ := hf a b
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z hz
  rw [inv_apply, norm_inv, Real.log_inv, neg_mul, ← neg_sub', abs_neg]
  exact ⟨inv_ne_zero hz.1,hz.2⟩

lemma VerticalRate.div (hf : f.VerticalRate c) (hg : g.VerticalRate d) :
    (f/g).VerticalRate (c-d) := by rw [div_eq_mul_inv, sub_eq_add_neg]; exact hf.mul hg.inv

lemma verticalRate_one : (1:MerUnits).VerticalRate 0 := by
  intro a b
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [verticalEnd_ge (Icc a b) 1] with z hz
  simpa using Real.log_nonneg hz

lemma VerticalRate.poly (hf : f.VerticalRate c) (hc : c ≤ 0) : (f:Mer).IsVerticalPoly := by
  intro a b
  obtain ⟨C,_,h⟩ := hf a b
  refine ⟨⌈C⌉, Mer.VerticalBound.of_bound ?_⟩
  filter_upwards [h, verticalEnd_ge (Icc a b) 1] with z hz hi
  rw [val_apply, ← Real.log_le_log_iff (norm_pos_iff.mpr hz.1) (by positivity), Real.log_zpow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Int.le_ceil C) (Real.log_nonneg hi))
  linarith [(abs_le.mp hz.2).2, mul_nonpos_of_nonpos_of_nonneg hc (abs_nonneg z.im)]

lemma VerticalRate.rapid (hf : f.VerticalRate c) (hc : c < 0) : (f:Mer).IsVerticalRapid := by
  intro a b k
  obtain ⟨C,_,h⟩ := hf a b
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((Real.isLittleO_log_id_atTop.const_mul_left
    (C-k)).bound (neg_pos.mpr hc))
  apply Mer.VerticalBound.of_bound
  filter_upwards [h, verticalEnd_ge (Icc a b) 1, verticalEnd_ge (Icc a b) T] with z hz hi hi'
  rw [val_apply, ← Real.log_le_log_iff (norm_pos_iff.mpr hz.1) (by positivity), Real.log_zpow]
  specialize hT _ hi'
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg (abs_nonneg _)] at hT
  linarith [(abs_le.mp hz.2).2, (abs_le.mp hT).2]

private lemma log_shift {x y : ℝ} (hx : 0 < x) (hy : 2 ≤ y) (h : x ≤ 2*y) :
    Real.log x ≤ 2 * Real.log y := by
  rw [two_mul, ← Real.log_mul (by linarith) (by linarith)]
  exact Real.log_le_log hx (by nlinarith)

lemma VerticalRate.comp (hf : f.VerticalRate c) (φ : ℂ → ℂ)
    (e : ∀ z, ‖g z‖ = ‖f (φ z)‖)
    (h : ∀ a b : ℝ, ∃ a' b' : ℝ, ∀ z : ℂ, z.re ∈ Icc a b → (φ z).re ∈ Icc a' b')
    {M : ℝ} (hm : 0 ≤ M) (h' : ∀ z, |abs (φ z).im - abs z.im| ≤ M) :
    g.VerticalRate c := by
  intro a b
  obtain ⟨a',b',hre⟩ := h a b
  obtain ⟨C,hC,hf⟩ := hf a' b'
  obtain ⟨T,hT⟩ := eventually_verticalEnd.mp hf
  refine ⟨C*2+|c| * M, by positivity, ?_⟩
  filter_upwards [verticalEnd_mem (Icc a b), verticalEnd_ge _ (T+M), verticalEnd_ge _ (2+M),
    verticalEnd_ge _ (Real.exp 1)] with z hz hi hj hk
  have him := abs_le.mp (h' z)
  obtain ⟨hne,hb⟩ := hT (φ z) (hre z hz) (by linarith)
  rw [← norm_ne_zero_iff, e]
  refine ⟨norm_ne_zero_iff.mpr hne, ?_⟩
  rw [add_mul, mul_assoc C]
  refine (abs_sub_le _ (c * abs (φ z).im) _).trans (add_le_add (hb.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (log_shift (by linarith) (by linarith) (by linarith)) hC.le
  · rw [← mul_sub, abs_mul]
    apply le_trans _ (le_mul_of_one_le_right (by positivity)
      ((Real.le_log_iff_exp_le (by linarith)).mpr hk))
    exact mul_le_mul_of_nonneg_left (h' z) (abs_nonneg _)

lemma VerticalRate.translate (hf : f.VerticalRate c) (w : ℂ) :
    (f.translate w).VerticalRate c := by
  refine hf.comp (· + w) (fun _ ↦ rfl) ?_ (abs_nonneg w.im) ?_
  · exact fun a b ↦ ⟨a+w.re, b+w.re, fun _ hz ↦
      ⟨add_le_add_left hz.1 _, add_le_add_left hz.2 _⟩⟩
  · intro z
    simpa using abs_abs_sub_abs_le_abs_sub (z+w).im z.im

lemma VerticalRate.reflect (hf : f.VerticalRate c) (w : ℂ) :
    (f.reflect w).VerticalRate c := by
  refine hf.comp (w - ·) (fun _ ↦ rfl) ?_ (abs_nonneg w.im) ?_
  · intro a b
    refine ⟨w.re-b,w.re-a,fun z hz ↦ ?_⟩
    rw [Complex.sub_re]
    exact ⟨sub_le_sub_left hz.2 _, sub_le_sub_left hz.1 _⟩
  · intro z
    simpa using abs_abs_sub_abs_le_abs_sub (w-z).im (-z.im)

lemma verticalRate_Gammaℝ : Gammaℝ.VerticalRate (-(π/4)) := by
  intro a b
  obtain ⟨C,hC,h⟩ := Gammaℝ_vertical a b
  let R := |a| + |b| + 1
  have hR : 0 < R := by unfold R; positivity
  refine ⟨C+R,add_pos hC hR,?_⟩
  filter_upwards [verticalEnd_mem (Icc a b), verticalEnd_ge _ 2,
    verticalEnd_ge _ (Real.exp 1)] with z hz hi hj
  rw [Gammaℝ_apply]
  refine ⟨Gammaℝ_ne_zero_of_im (abs_pos.mp (by linarith)), ?_⟩
  have hx : |z.re-1| ≤ R := by
    unfold R; rw [abs_le]
    constructor <;> linarith [hz.1,hz.2,neg_le_abs a,abs_nonneg a,le_abs_self b,abs_nonneg b]
  rw [neg_mul, sub_neg_eq_add, ← sub_add_cancel (Real.log _ + _)
      ((z.re-1)/2 * Real.log (2+|z.im|)), add_mul]
  refine (abs_add_le ..).trans (add_le_add ((h z hz (by linarith)).trans
    (le_mul_of_one_le_right hC.le ((Real.le_log_iff_exp_le (by linarith)).mpr hj))) ?_)
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (Real.log_nonneg (by linarith))]
  calc
    _ ≤ R/2 * (2*Real.log |z.im|) :=
      mul_le_mul (by gcongr) (log_shift (by linarith) hi (by linarith))
        (Real.log_nonneg (by linarith)) (by positivity)
    _ = _ := by ring

lemma verticalRate_Gammaℂ : Gammaℂ.VerticalRate (-(π/2)) := by
  rw [Gammaℂ_eq, show -(π/2) = -(π/4) + -(π/4) by ring]
  exact verticalRate_Gammaℝ.mul (verticalRate_Gammaℝ.translate 1)

lemma isVerticalRapid_Gammaℝ : (Gammaℝ:Mer).IsVerticalRapid :=
  verticalRate_Gammaℝ.rapid (by have := Real.pi_pos; linarith)

lemma isVerticalPoly_Gammaℝ_ratio (a b : ℂ) :
    (↑(Gammaℝ.translate a / Gammaℝ.reflect b) : Mer).IsVerticalPoly :=
  ((verticalRate_Gammaℝ.translate a).div (verticalRate_Gammaℝ.reflect b)).poly (by simp)

lemma entireOrderOne_inv_Gammaℝ : Gammaℝ⁻¹.EntireOrderOne where
  ord_nonneg z := by rw [ord_inv, ord_Gammaℝ]; split <;> decide
  growth _ ha := by
    simpa only [inv_apply, Gammaℝ_apply] using Gammaℝ_inv_bound ha

end OAI.NumberTheory.Langlands.MerUnits
