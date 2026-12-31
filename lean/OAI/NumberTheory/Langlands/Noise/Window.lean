module

public import OAI.NumberTheory.Langlands.EN.CapDefs
import OAI.NumberTheory.Langlands.Noise.Interval
import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Thermal window and cycle calibration

Paper 8 speed calibration by integrating over a window of log standard deviations.
Entrances near the left endpoint are close to temperature 1 while those near the
right are close to temperature 0; the exchange approximates a translation.
Instead of piecewise coupling and appealing to barycenters on discontinuous data,
we do the cancellation directly at the level of integrated energy differences.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open EN Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

/-- Interval barycenter scaled up by window width. -/
public def window (a b : ℝ) (f : ℝ → State G A) : State G A :=
  dilate (b-a) (Interval.center a b f)

namespace Window

open Geometry.Langlands Langlands

open Set _root_.OAI.NumberTheory.Langlands.Noise.Interval

variable {a b : ℝ} (h : a < b) {f g : ℝ → State G A}

public section

include h

lemma mem (hf : Continuous f) {s : Set (State G A)} (hs : GeoConvex s) (hc : IsClosed s)
    (hd : ∀ x ∈ s, dilate (b-a) x ∈ s) (hx : ∀ t ∈ Icc a b, f t ∈ s) :
    window a b f ∈ s :=
  hd _ (Interval.mem h hf hs hc hx)

variable [IsCone G]

lemma continuous {T : Type*} [TopologicalSpace T]
    {f : T → ℝ → State G A} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => window a b (f x) :=
  continuous_const.dilate (Interval.continuous h hf)

lemma push_eq (hf : Continuous f) (e : Gate A B) :
    push e (window a b f) = window a b (fun t => push e (f t)) := by
  rw [window, push_dilate, map h hf (isometry_push e)]
  rfl

lemma dist_le (hf : Continuous f) (hg : Continuous g)
    {r : ℝ} (hr : ∀ t ∈ Icc a b, dist (f t) (g t) ≤ r) :
    dist (window a b f) (window a b g) ≤ (b-a)*r := by
  have h₀ := (sub_pos.mpr h).le
  rw [window, window, dist_dilate _ _ h₀]
  exact mul_le_mul_of_nonneg_left (Interval.dist_le h hf hg hr) h₀

lemma zero : window a b (fun _ => 0) = (0 : State G A) := by
  rw [window, Interval.const h, dilate_zero]

open WithLp in
lemma tensor (hf : Continuous f) {g : ℝ → State G B} (hg : Continuous g) :
    window a b (fun t => f t ⊗ₑ g t) = window a b f ⊗ₑ window a b g := by
  have hT : Isometry (fun p : WithLp 2 (State G A × State G B) => p.fst ⊗ₑ p.snd) := by
    refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_tens_sq, dist_sq_prodLp]
  have ht : Continuous fun t => toLp 2 (f t, g t) :=
    (prod_continuous_toLp ..).comp (hf.prodMk hg)
  have hc := map h ht hT
  rw [Interval.prod h hf hg] at hc
  change center a b f ⊗ₑ center a b g = center a b (fun t => f t ⊗ₑ g t) at hc
  rw [window, ← hc, dilate_tens]
  rfl

open _root_.Filter in
lemma caps {C : ALab K} {f : ℝ → State G C.lab} (hf : Continuous f)
    (hc : ∀ t ∈ Icc a b, Caps C (f t) 0 1) :
    Caps C (window a b f) 0 (b-a) := by
  let s := {x : State G C.lab | Caps C x 0 1}
  have hv : GeoConvex s := fun _ hx _ hy t _ _ => Caps.interp hx hy t
  have hs : IsClosed s := by
    refine IsSeqClosed.isClosed ?_
    exact fun _ _ hu h => Caps.of_tendsto h tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall hu)
  have cap := Caps.dilate (Interval.mem h hf hv hs hc) (sub_pos.mpr h).le
  rw [mul_zero, mul_one] at cap
  exact cap

end

open intervalIntegral

private lemma edge (hf : Continuous f) (p q x : State G A) {s E : ℝ}
    (hx : ∀ t ∈ uIcc a (a+s), dist (f t) x ≤ E) :
    |(∫ t in a..a+s, delta p q (f t)) - s * delta p q x| ≤
      2 * dist p q * E * |s| := by
  have h₀ : 0 ≤ 2 * dist p q := by positivity
  have hb : ∀ t ∈ uIoc a (a+s), ‖delta p q (f t) - delta p q x‖ ≤ 2 * dist p q * E := by
    intro t ht
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    have b := mul_le_mul_of_nonneg_left (hx t (uIoc_subset_uIcc ht)) h₀
    exact ⟨(delta_le ..).trans b, (delta_le ..).trans (by rwa [dist_comm x])⟩
  have H := norm_integral_le_of_norm_le_const hb
  have cf : Continuous fun t => delta p q (f t) := (continuous_delta p q).comp hf
  rwa [integral_sub (cf.intervalIntegrable ..) intervalIntegrable_const, integral_const,
    add_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs] at H

include h in
private lemma exchange (hf : Continuous f) (p q : State G A) {s L R : ℝ}
    (hl : ∀ t ∈ uIcc a (a+s), dist (f t) (anchor G A 1) ≤ L)
    (hr : ∀ t ∈ uIcc b (b+s), dist (f t) 0 ≤ R) :
    (∫ t in a..b, delta p q (warm (f t) (-s / (b-a)))) -
      (∫ t in a..b, delta p q (f (t+s))) ≤
      2 * dist p q * ((L+R)*|s|) := by
  have i u v : IntervalIntegrable (fun t => delta p q (f t)) MeasureTheory.volume u v :=
    ((continuous_delta p q).comp hf).intervalIntegrable ..
  have change_temp (z : State G A) (w : ℝ) : delta p q (warm z w) =
      delta p q z + w * (delta p q (anchor G A 1) - delta p q 0) := by
    simp only [delta, anchor, dist_warm_sq]
    ring
  simp only [change_temp]
  rw [integral_add (i ..) intervalIntegrable_const, integral_const, smul_eq_mul,
    ← mul_assoc, mul_div_cancel₀ _ (sub_pos.mpr h).ne',
    integral_comp_add_right (fun t => delta p q (f t))]
  have left := (abs_le.mp (edge hf p q _ hl)).2
  have right := (abs_le.mp (edge hf p q _ hr)).1
  have e₁ := integral_add_adjacent_intervals (i a b) (i b (b+s))
  have e₂ := integral_add_adjacent_intervals (i a (a+s)) (i (a+s) (b+s))
  linear_combination left + right + e₁ - e₂

include h in
/-- Translating the moving average window corresponds approximately to cooling,
provided the curve is close to temperature 1 on the left piece and to zero on the
right piece. The error is proportional to the translation length, even for small shifts. -/
public lemma shift [IsCone G] (hf : Continuous f) {s L R : ℝ}
    (hl : ∀ t ∈ uIcc a (a+s), dist (f t) (anchor G A 1) ≤ L)
    (hr : ∀ t ∈ uIcc b (b+s), dist (f t) 0 ≤ R) :
    dist (warm (window a b f) (-s)) (window a b (fun t => f (t+s))) ≤ (L+R)*|s| := by
  have hw := sub_pos.mpr h
  have E : 0 ≤ L+R := add_nonneg (dist_nonneg.trans (hl a left_mem_uIcc))
    (dist_nonneg.trans (hr b left_mem_uIcc))
  have e := dilate_warm (center a b f) (-s / (b-a)) hw.le
  rw [map h hf (isometry_warm G A _), mul_div_cancel₀ _ hw.ne'] at e
  rw [window, window, ← e, dist_dilate _ _ hw.le]
  exact Interval.compare h (hf.warm continuous_const) (hf.comp (continuous_id.add continuous_const))
    (mul_nonneg E (abs_nonneg _)) (fun p q => exchange h hf p q hl hr)

end Window
end OAI.NumberTheory.Langlands.Noise
