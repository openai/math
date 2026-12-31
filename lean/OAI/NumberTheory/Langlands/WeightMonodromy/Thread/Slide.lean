module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Tools
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
import OAI.NumberTheory.Langlands.Tensor.BasicOps

/-!
# Dynamic shifts

Shifting a raw presentation by amounts varying with the index,
assuming finite limit. Only that limit affects the model point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Filter Topology Tensor

variable {K : Type} [Field K] {T : Thermal K} {A : Row Wires}

namespace Thermal.Raw

/-- Dynamic scalar shift. -/
def slide (x : T.Raw A) (c : Index → ℝ) : T.Raw A where
  dn i t := (x.dn i t).shift (i.s * c i)
  up i t := (x.up i t).shift (-(i.s * c i))

theorem slide_const (x : T.Raw A) (z : ℝ) :
    x.slide (fun _ => z) = x.shift z := rfl

private lemma rescale (v : EReal) (s c L : ℝ) (hs : 0 < s) :
    (v + ↑(s*c))/s - L = (v/s - L) + c := by
  have div : (v + ↑(s*c))/s = v/s + ↑(s*c)/(s:EReal) :=
    EReal.right_distrib_of_nonneg_of_ne_top
      (x := (s:EReal)⁻¹)
      (by rw [← EReal.coe_inv]; exact_mod_cast (inv_pos.mpr hs).le)
      (by rw [← EReal.coe_inv]; simp) ..
  rw [div, ← EReal.coe_div, mul_div_cancel_left₀ _ hs.ne',
    sub_eq_add_neg, sub_eq_add_neg, add_right_comm]

variable [SheetAPI]

theorem price_slide_left (x y : T.Raw A) (c : Index → ℝ) J i w :
    T.price (x.slide c) y J i w = T.price x y J i w + c i := by
  unfold slide price connect
  rw [Sheet.zipWith_shift_left, (T.law i w).toLaw.sheet.shift, rescale _ _ _ _ i.s_pos]

theorem price_slide_right (x y : T.Raw A) (c : Index → ℝ) J i w :
    T.price x (y.slide c) J i w = T.price x y J i w + ↑(-c i) := by
  unfold slide price connect
  rw [Sheet.place_shift, Sheet.zipWith_shift_right, (T.law i w).toLaw.sheet.shift,
    ← mul_neg, rescale _ _ _ _ i.s_pos]

theorem Good.slide {x : T.Raw A} (hx : x.Good)
    {c : Index → ℝ} {z} (hc : Tendsto c omega.f (𝓝 z)) :
    (x.slide c).Good where
  supported := by
    filter_upwards [hx.supported] with i hi t
    simpa only [Raw.slide, Sheet.support_shift] using hi t
  partner J hJ ε hε := by
    filter_upwards [hx.partner J hJ ε hε] with i hi w
    rw [price_slide_left, price_slide_right, add_assoc, ← EReal.coe_add,
      neg_add_cancel, EReal.coe_zero, add_zero]
    exact hi w
  bounded_dn J hJ := by
    obtain ⟨C,hC⟩ := hx.bounded_dn J hJ
    refine ⟨C + (z+1), ?_⟩
    filter_upwards [hC, hc.eventually (ge_mem_nhds (lt_add_one z))] with i hi hi' w
    rw [price_slide_left, EReal.coe_add]
    exact add_le_add (hi w) (EReal.coe_le_coe hi')
  bounded_up J hJ := by
    obtain ⟨C,hC⟩ := hx.bounded_up J hJ
    refine ⟨C + (-z+1), ?_⟩
    filter_upwards [hC, hc.neg.eventually (ge_mem_nhds (lt_add_one (-z)))] with i hi hi' w
    rw [price_slide_right, EReal.coe_add]
    exact add_le_add (hi w) (EReal.coe_le_coe hi')

end Thermal.Raw

open Thermal.Raw

theorem Model.pt_slide [SheetAPI] [ThreadAPI] (M : Model T)
    {x : T.Raw A} (hx : x.Good)
    {c : Index → ℝ} {z} (hc : Tendsto c omega.f (𝓝 z)) :
    M.pt (x.slide c) = BT.shift (M.pt x) z := by
  rw [← M.pt_shift hx z]
  apply M.eq_of_prices (hx.slide hc) (hx.shift z)
  intro J hJ
  rw [← slide_const]
  unfold Thermal.Prices
  simp_rw [price_slide_left, price_slide_right, add_assoc, ← EReal.coe_add]
  have lim := (hc.const_add (-z)).comp T.tendsto_trial
  rw [neg_add_cancel] at lim
  have both := (EReal.continuousAt_add_coe_coe 0 0).tendsto.comp
    ((hx.prices_self hJ).prodMk_nhds (EReal.tendsto_coe.mpr lim))
  simpa [Function.comp_def] using both

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
