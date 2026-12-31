module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GaussianPot

/-!
# Coupon partial-income calculation

A marker payout `v`; integrated against a newly added age increment.
At height `t`, coupons worth at least that height cover the new age.
Here we calculate the slope bound from such coupons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open Combinatorics.Langlands

open ProbabilityTheory _root_.MeasureTheory

local notation "γ" => gaussianReal 0 1

def coupon (v g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if t ≤ v x then g x else 0

def rise (v f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (g x - f x) * min t (v x) ∂γ

def share (v f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x, max (f x) (coupon v g t x) ∂γ) - ∫ x, f x ∂γ

structure Coupon (v f g : ℝ → ℝ) : Prop where
  f_nonneg (x) : 0 ≤ f x
  fg (x) : f x ≤ g x
  mono_v : Monotone v
  mono_f : Monotone f
  mono_g : Monotone g
  g_bound : ∃ c, ∀ x, g x ≤ c
  integ : Integrable v γ

namespace Coupon

variable {v f g : ℝ → ℝ} (h : Coupon v f g)

include h

lemma g_nonneg (x) : 0 ≤ g x := (h.f_nonneg x).trans (h.fg x)

lemma mono (t) : Monotone (coupon v g t) := by
  intro x y hxy
  unfold coupon
  split
  · rw [ite_eq_left (le_trans ‹_› (h.mono_v hxy))]
    exact h.mono_g hxy
  · split <;> [exact h.g_nonneg _;exact le_rfl]

lemma le (t) : coupon v g t ≤ g := by
  intro x
  unfold coupon
  split <;> [exact le_rfl;exact h.g_nonneg _]

lemma nonneg (t) : 0 ≤ coupon v g t := by
  intro x
  unfold coupon
  split <;> [exact h.g_nonneg _;exact le_rfl]

lemma integ_le {F : ℝ → ℝ} (hm : Measurable F) (hf : 0 ≤ F) (hle : F ≤ g) :
    Integrable F γ := by
  obtain ⟨c,hc⟩ := h.g_bound
  refine Integrable.of_bound hm.aestronglyMeasurable c (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (hf x)]
  exact (hle x).trans (hc x)

lemma integ_f : Integrable f γ := h.integ_le h.mono_f.measurable h.f_nonneg h.fg

lemma integ_gain {F : ℝ → ℝ} (hF : Integrable F γ) :
    Integrable (fun x => (g x - f x) * F x) γ := by
  obtain ⟨c,hc⟩ := h.g_bound
  refine hF.bdd_mul (c := c) (h.mono_g.measurable.sub h.mono_f.measurable).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (h.fg x))]
  exact (sub_le_self _ (h.f_nonneg x)).trans (hc x)

lemma integ_rise (t) : Integrable (fun x => (g x - f x) * min t (v x)) γ :=
  h.integ_gain ((integrable_const _).inf h.integ)

lemma step {s t} (hst : s ≤ t) :
    rise v f g t - rise v f g s ≤ (t-s) * share v f g s := by
  have hm : Integrable (fun x => max (f x) (coupon v g s x)) γ :=
    h.integ_f.sup (h.integ_le (h.mono s).measurable (h.nonneg s) (h.le s))
  rw [rise,rise,share, ← integral_sub hm h.integ_f, ← integral_const_mul,
    ← integral_sub (h.integ_rise t) (h.integ_rise s)]
  refine integral_mono ((h.integ_rise t).sub (h.integ_rise s))
    ((hm.sub h.integ_f).const_mul _) (fun x => ?_)
  dsimp
  unfold coupon
  split
  · rename_i hx
    rw [max_eq_right (h.fg x), min_eq_left hx, ← mul_sub, mul_comm (t-s)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (min_le_left ..) le_rfl) (sub_nonneg.mpr (h.fg x))
  · rename_i hx
    rw [max_eq_left (h.f_nonneg x), min_eq_right (lt_of_not_ge hx).le,
      min_eq_right ((lt_of_not_ge hx).le.trans hst), sub_self, sub_self, mul_zero]

lemma end_le {t} (hv : ∀ x, v x ≤ t) :
    (∫ x, (g x - f x) * v x ∂γ) ≤ rise v f g t - rise v f g 0 := by
  simp only [rise, fun x => min_eq_right (hv x)]
  exact le_sub_iff_add_le.mpr <| add_le_of_nonpos_right (integral_nonpos (fun x =>
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.fg x)) (min_le_left ..)))

end Coupon

open ArithmeticIntersections

variable {K : GField} {b w L : ℝ} {I : FBand b}
  {k a : K.G → ℝ} {f g : K.G → ℝ → ℝ} {i : K.G}

/-- Contact payout, reduced by a constant error `e` (in log-contact units). -/
def payout (I : FBand b) (k : K.G → ℝ) (f : K.G → ℝ → ℝ) (i : K.G) (e : ℝ)
    (x : ℝ) :=
  I.lower * (graphRow k i (fun j => f j x) - e)

lemma Eligible.row_integrable (hf : Eligible I w L a f) (k : K.G → ℝ) (i : K.G) :
    Integrable (fun x => graphRow k i (fun j => f j x)) γ :=
  hf.integrable (show Continuous (graphRow k i) from by unfold graphRow; fun_prop)

lemma payout_coupon (hk : GraphKernel k)
    (hf : Eligible I w L a f) (hg : Eligible I w L a g) (hb : Bump i f g)
    (e : ℝ) : Coupon (payout I k f i e) (f i) (g i) where
  f_nonneg := hf.nonneg i
  fg := hb.le i
  mono_v := fun _ _ h => mul_le_mul_of_nonneg_left
    (sub_le_sub (hk.row_mono _ (fun j => hf.mono j h)) le_rfl) I.lower_pos.le
  mono_f := hf.mono i
  mono_g := hg.mono i
  g_bound := ⟨a i,hg.le i⟩
  integ := ((hf.row_integrable k i).sub (integrable_const _)).const_mul _

lemma payout_lower (hk : GraphKernel k)
    (hf : Eligible I w L a f) (hg : Eligible I w L a g) (hb : Bump i f g)
    {δ D : ℝ} (hδ : ∀ x, g i x - f i x ≤ δ) (hD : 0 ≤ D) :
    I.lower * (pot k g - pot k f - D * δ ^ 2) ≤
      ∫ x, (g i x - f i x) * payout I k f i (D * δ) x ∂γ := by
  have hc := payout_coupon hk hf hg hb (D * δ)
  have hi := hc.integ_gain (hf.row_integrable k i)
  have hδ0 := (sub_nonneg.mpr (hb.le i 0)).trans (hδ 0)
  have he : (∫ _ : ℝ, D * δ ^ 2 ∂γ) = D * δ ^ 2 := by simp
  rw [hf.pot_change hg (fun j hj => hb.eq hj) hk, ← he, ← integral_sub hi (integrable_const _),
    ← integral_const_mul]
  refine integral_mono ((hi.sub (integrable_const _)).const_mul _) (hc.integ_gain hc.integ)
    (fun x => ?_)
  dsimp
  rw [payout,mul_left_comm (g i x - _)]
  refine mul_le_mul_of_nonneg_left ?_ I.lower_pos.le
  linarith only [mul_le_mul_of_nonneg_left (hδ x) (mul_nonneg hD hδ0)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
