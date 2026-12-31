module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Beta
public import OAI.NumberTheory.Langlands.BTDefs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Two-sided displacement by probing along a segment

Change of method for §36 of Paper 4 (`rates:two-sided`). We will be able
to use the **exact** direction, and want to know that lattice shifts on
the generic cut have little loss. In this file: such an estimate follows
from a one-sided displacement bound depending only on the *initial*
tangent bias of that direction, if available at every point of the
segment in question. This is a telescoping argument by continuous
induction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Langlands

open _root_.Filter Topology

variable {X : Type*} [MetricSpace X]
variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]

/-- Exponential error rank at a pricing probe. Parameters:
* `L` the log Gaussian expense (minus voltage threshold, plus half variance);
* `m` the pricing margin;
* `d` probe norm;
* `c` tilting parameter. -/
def toll (L m d c : ℝ) : ℝ :=
  Real.exp (L - c*m + (c*d)^2 / 2)

/-- One-sided displacement bound along any segment, in terms of
the bias there. -/
def Tariffs (f : X → Y) (ξ : Tits X) (L : ℝ) : Prop :=
  ∀ o b : X, ∃ a : ℝ, Bias ξ o b a ∧ ∀ (s c : ℝ), 0 < c →
    gap (f b) (shift (f o) s) ≤ toll L (s-a) (dist o b) c / c

variable {f : X → Y} {ξ : Tits X} {L c m : ℝ}

theorem toll_mono {L L' m m' d d' c : ℝ} (hc : 0 ≤ c) (hL : L ≤ L') (hm : m' ≤ m)
    (hd : 0 ≤ d) (hd' : d ≤ d') :
    toll L m d c ≤ toll L' m' d' c := by
  unfold toll
  gcongr

theorem toll_scaled (L m d c : ℝ) {t : ℝ} (ht : 0 < t) :
    toll L (t*m) (t*d) (c/t) / (c/t) = t * (toll L m d c / c) := by
  have h (a : ℝ) : c/t*(t*a) = c*a := by
    rw [← mul_assoc, div_mul_cancel₀ c ht.ne']
  rw [toll,toll,h,h,div_div_eq_mul_div]
  ring

variable [CAT0 X]

private theorem step (h : Tariffs f ξ L) (hc : 0 < c)
    (x y : X) {d r m' : ℝ} (hr : 0 < r) (hd : dist x y = r*d) (hm : m' < m) :
    ∃ t : ℝ, ∃ (_ : 0 < t), ∃ (_ : t ≤ 1),
      let z := interp x y t
      gap (f z) (shift (f x) (beta ξ x z + (t*r)*m)) ≤ (t*r)*(toll L m' d c / c) := by
  obtain ⟨a,ha,-⟩ := h x y
  unfold Bias at ha
  have lt : a - r*(m-m') < a := sub_lt_self _ (mul_pos hr (sub_pos.mpr hm))
  obtain ⟨t, ⟨ht,ht'⟩, hu⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and (ha.eventually (lt_mem_nhds lt))).exists
  refine ⟨t,ht,ht',?_⟩
  intro z
  have hz : dist x z = (t*r)*d := by
    rw [dist_comm, dist_interp_left _ _ ht.le ht', hd, mul_assoc]
  have tr := mul_pos ht hr
  obtain ⟨b,hb,H⟩ := h x z
  apply (H _ _ (div_pos hc tr)).trans
  rw [hb.uniq (Bias.interp ha ht ht'), ← toll_scaled _ _ _ _ tr]
  refine div_le_div_of_nonneg_right (toll_mono (div_pos hc tr).le le_rfl ?_
    dist_nonneg hz.le) (div_pos hc tr).le
  have hu' : a - r*(m-m') < beta ξ x z / t := hu
  linarith [(lt_div_iff₀ ht).mp hu']

variable [MetricSpace Y] [BTMetric Y]

/-- Transport the displacement bound along a segment to get the Busemann
shift. Symmetric under swapping `o b`. -/
theorem Tariffs.bound (h : Tariffs f ξ L) (hf : Continuous f) (o b : X)
    (hc : 0 < c) (m : ℝ) :
    gap (f b) (shift (f o) (beta ξ o b + m)) ≤ toll L m (dist o b) c / c := by
  have lim : Tendsto (fun m' ↦ toll L m' (dist o b) c / c) (𝓝[<] m)
      (𝓝 (toll L m (dist o b) c / c)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    unfold toll
    exact (((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).add
      tendsto_const_nhds).rexp).div_const _
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with m' hm
  let budget := toll L m' (dist o b) c / c
  let x := interp o b
  let s := fun t ↦ beta ξ o (x t) + t*m
  let S := {t : ℝ | gap (f (x t)) (shift (f o) (s t)) ≤ t*budget}
  suffices 1 ∈ S from by simpa [S,s,x] using this
  have cx : Continuous x := continuous_const.interp continuous_const continuous_id
  have cs : Continuous s := ((continuous_beta ξ o).comp cx).add
    (continuous_id.mul continuous_const)
  have closed : IsClosed S := isClosed_le (BTMetric.continuous_gap.comp
    ((hf.comp cx).prodMk (BTMetric.continuous_shift.comp (continuous_const.prodMk cs))))
    (continuous_id.mul continuous_const)
  apply (closed.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt
    (by simp [S,s,x]) zero_le_one
  rintro t ⟨ht,ht0,ht1⟩
  have hr := sub_pos.mpr ht1
  obtain ⟨u,hu,hu',nextStep⟩ := step h hc (x t) b hr
    (dist_interp_right o b ht0 ht1.le) hm
  let d := u*(1-t)
  have hx : x (d+t) = interp (x t) b u := by
    have H := interp_interp o b ht0 ht1.le zero_le_one le_rfl hu.le hu'
    rw [interp_one, show (1-u)*t + u*1 = d+t by unfold d; ring] at H
    exact H.symm
  have hd : 0 < d := mul_pos hu hr
  have hd' : d ≤ 1-t := mul_le_of_le_one_left hr.le hu'
  refine ⟨d+t, ?_, lt_add_of_pos_left _ hd, by linarith⟩
  let cost := beta ξ (x t) (x (d+t)) + d*m
  have he : s (d+t) = s t + cost := by
    simp only [s,cost]
    rw [← beta_add ξ o (x t) (x (d+t))]
    ring
  change gap _ (shift _ _) ≤ _
  rw [he, ← shift_shift, add_mul]
  apply (gap_triangle _ (shift (f (x t)) cost) _).trans
  rw [gap_shift_shift]
  refine add_le_add ?_ ht
  rwa [← hx] at nextStep

open MeasureTheory Set

/-- Tail bound implies call bound needed in Tariffs. -/
theorem call_le_toll (μ : Measure ℝ)
    {L a d c : ℝ} (hc : 0 < c) (h : ∀ t : ℝ, μ.real (Ici t) ≤ toll L (t-a) d c) (s : ℝ) :
    ∫ t, max (t-s) 0 ∂μ ≤ toll L (s-a) d c / c := by
  let g := fun t ↦ max (t-s) 0
  by_cases hg : Integrable g μ
  · rw [hg.integral_eq_integral_meas_le (.of_forall fun _ ↦ le_max_right _ _)]
    have hc' := neg_neg_of_pos hc
    calc
      _ ≤ ∫ t in Ioi 0, toll L (s-a) d c * Real.exp (-c*t) := by
        apply integral_mono_of_nonneg (.of_forall fun _ ↦ measureReal_nonneg)
          (Integrable.const_mul (integrableOn_exp_mul_Ioi hc' 0) _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have eq : {z | t ≤ g z} = Ici (t+s) := by
          have hnt : ¬ t ≤ 0 := not_le.mpr ht
          ext z
          simp [g, hnt, le_sub_iff_add_le]
        rw [eq]
        refine (h _).trans_eq ?_
        rw [toll,toll, ← Real.exp_add]
        congr 1
        ring
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Ioi hc', mul_zero, Real.exp_zero,
          neg_div_neg_eq]
        ring
  · rw [integral_undef hg]
    exact div_nonneg (Real.exp_pos _).le hc.le

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
