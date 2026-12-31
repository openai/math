module

public import OAI.NumberTheory.Langlands.Price.Highland.Inversion
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# Uniform continuity in zoom coordinate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland

open Complex (I)
open Filter Topology Set

variable {C : TriCat.{0}} {P : ℂ → Price C} {F : C → Polynomial ℂ} {D d : ℕ} {A Y : ℝ}

def angle (d : ℕ) (v : ℂ) : ℝ := d * (1 - v.arg / Real.pi)
def gain (d : ℕ) (v : ℂ) : ℝ := (‖v‖ ^ d)⁻¹

variable {δ : ℝ} {v : ℂ}

lemma gain_pos (d) (hv : v ∈ uhp) : 0 < gain d v := inv_pos.mpr (pow_pos (normpos hv) _)

lemma zoom_twice (s : 0 < δ) (hv : v ∈ uhp) :
    zoom P d δ v = ((P (δ*v)).scale ((δ^d)⁻¹) 0).scale (gain d v) (angle d v) := by
  rw [scale_scale _ (by positivity) (gain_pos d hv)]
  simp [zoom,gain,angle,mul_pow,mul_comm]

private def level (d : ℕ) (v : ℂ) : ℂ := gain d v * ray (angle d v)

private def offset (D d : ℕ) (v w : ℂ) : ℝ :=
  (D / min v.im w.im * ‖w-v‖) +
    (|angle d v - angle d w| + ‖level d w - level d v‖ / min (gain d v) (gain d w))

theorem haze (p : Drop P F D d Y A) (hv : v ∈ uhp) :
    ∃ c : ℂ → ℝ, Tendsto c (𝓝 v) (𝓝 0) ∧
      ∀ w ∈ uhp, ∀ δ : ℝ, 0 < δ →
        (zoom P d δ v).Close (zoom P d δ w) (c w) := by
  have a : ContinuousAt (angle d) v := by
    have inSlit : v ∈ Complex.slitPlane := Or.inr (ne_of_gt hv)
    exact continuousAt_const.mul (continuousAt_const.sub ((Complex.continuousAt_arg inSlit).div_const _))
  have g : ContinuousAt (gain d) v := by
    have := normpos hv
    unfold gain; fun_prop (disch := positivity)
  have l : ContinuousAt (level d) v :=
    (Complex.continuous_ofReal.continuousAt.comp g).mul (continuous_ray.continuousAt.comp a)
  refine ⟨offset D d v, ?_, fun w hw δ s => ?_⟩
  · rw [← show offset D d v v = 0 by simp [offset]]
    change ContinuousAt _ _
    have := gain_pos d hv
    change 0 < v.im at hv
    unfold offset
    fun_prop (disch := positivity)
  have h := p.vertical.close (scale_in s hv) (scale_in s hw)
  have im (z : ℂ) : (δ * z).im = δ * z.im := by simp
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg s.le,
    im, im, ← mul_min_of_nonneg _ _ s.le,
    show (D : ℝ) / (δ * min v.im w.im) * (δ * ‖w-v‖) = (D : ℝ) / min v.im w.im * ‖w-v‖ by field_simp] at h
  rw [zoom_twice s hv, zoom_twice s hw]
  have x := gain_pos d hv
  have y := gain_pos d hw
  refine ((h.scale (by positivity : 0 < (δ^d)⁻¹) 0).scale x _).trans ?_
  set r := ‖level d w - level d v‖
  set b := min (gain d v) (gain d w)
  have e : r / b ≤ Real.exp (|angle d v - angle d w| + r/b) - 1 := by
    refine le_trans (le_add_of_nonneg_left (abs_nonneg (angle d v - angle d w))) ?_
    exact le_sub_iff_add_le.mpr (Real.add_one_le_exp _)
  refine scale_close _ x y (le_add_of_nonneg_right (by positivity))
    ((div_le_iff₀ x).mp ((div_le_div_of_nonneg_left (norm_nonneg _) (lt_min x y)
      (min_le_left ..)).trans e))
    ((div_le_iff₀ y).mp ((div_le_div_of_nonneg_left (norm_nonneg _) (lt_min x y)
      (min_le_right ..)).trans e))

lemma zoom_slide {t : ℝ} (h : 0 < t) :
    zoom P d δ (t*v) = zoom P d (δ*t) v := by
  simp [zoom, Complex.arg_real_mul _ h, abs_of_pos h, mul_assoc]

lemma flip_scale {r : ℝ} :
    flip (r*v) = (r⁻¹ : ℝ) * flip v := by
  simp [flip, mul_comm]

lemma up_haze (p : Drop P F D d Y A) (x y : ℝ) :
    ∃ t : ℝ, 0 < t ∧ y ≤ t ∧
      ∀ δ : ℝ, 0 < δ → (zoom P d δ (flip ⟨0,t⟩)).Close (zoom P d δ (flip ⟨x,t⟩)) 1 := by
  have hI : I ∈ uhp := by simp [uhp]
  obtain ⟨c,l,k⟩ := haze p (flipped hI)
  have s : Tendsto (fun t : ℝ => I + ((x/t : ℝ) : ℂ)) atTop (𝓝 I) := by
    simpa using tendsto_const_nhds (x := I) |>.add
      ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id))

  obtain ⟨t,ht,e,a⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop y).and
    ((l.comp ((flip_cont hI).tendsto.comp s)).eventually (gt_mem_nhds zero_lt_one)))).exists
  refine ⟨t,ht,e,fun δ h => ?_⟩
  rw [show (⟨0,t⟩ : ℂ) = t * I by apply Complex.ext <;> simp,
      show (⟨x,t⟩ : ℂ) = t * (I + ((x/t : ℝ) : ℂ)) by apply Complex.ext <;> simp; field_simp,
      flip_scale, flip_scale, zoom_slide (inv_pos.mpr ht), zoom_slide (inv_pos.mpr ht)]
  exact (k _ (flipped (by simp [uhp])) _ (by positivity)).mono a.le

end OAI.NumberTheory.Langlands.Price.Highland
