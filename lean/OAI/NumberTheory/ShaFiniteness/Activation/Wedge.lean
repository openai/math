module

public import OAI.NumberTheory.ShaFiniteness.Flags.ScoreOrder
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Wedge integrals

The integral of the length of the intersection of cuts at opposite thresholds
represents expected positive-part sum. Small overlap controls the norm of the
cone sum of two centered bounded flags.

We use the `Icc` integration convention for ease of applying the identity with
threshold sign change.
-/

public section
namespace OAI.NumberTheory.ShaFiniteness.Activation

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set Filter
variable {X : Type*} [Flags X] {x y : X} {a b R : ℝ}

lemma gap_of_cap (hx : InCap a b x) (hy : InCap a b y) :
    gap x y = ∫ t in Icc a b, gap (cut x t) (cut y t) := by
  rw [← integral_gap_cut, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases lt : t < a
  · simp [lt.not_ge, hx.cut_top lt.le, hy.cut_top lt.le]
  by_cases gt : b < t
  · simp [gt.not_ge, hx.cut_bot gt, hy.cut_bot gt]
  simp [not_lt.mp lt, not_lt.mp gt]

lemma d1_eq_of_len_eq (h : len x = len y) : d1 x y = 2 * gap x y := by
  rw [d1_eq]
  linarith only [gap_sub_rev x y, h]

lemma gap_clip (x y : X) (hab : a ≤ b) :
    gap (clip x a b) (clip y a b) = ∫ t in Icc a b, gap (cut x t) (cut y t) := by
  rw [gap_of_cap (inCap_clip _ hab) (inCap_clip _ hab), integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp [cut_clip, ht.1.not_ge, ht.2]

lemma gap_cadd_wedge (hx : InCap (-R) R x) (hy : InCap (-R) R y) :
    IntegrableOn (fun t => len (cut x t ⊓ cut y (-t))) (Icc (-R) R) ∧
    gap (cadd x y) 0 = ∫ t in Icc (-R) R, len (cut x t ⊓ cut y (-t)) := by
  obtain ⟨S, hS, hx', hy'⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hS.scores
  have := h.finite
  let f (t : ℝ) (ω : X → ℝ) : ℝ := if t ≤ ω x ∧ -t ≤ ω y then 1 else 0
  have hf : Integrable (Function.uncurry f) ((volume.restrict (Icc (-R) R)).prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun z => ?_)
    · refine Measurable.aestronglyMeasurable (Measurable.ite (?_ : MeasurableSet _) ?_ ?_)
      · change MeasurableSet
          ({z : ℝ × (X → ℝ) | z.1 ≤ z.2 x} ∩ {z : ℝ × (X → ℝ) | -z.1 ≤ z.2 y})
        apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop
      · exact measurable_const
      · exact measurable_const
    · simp [Function.uncurry, f]; split <;> simp
  have he (t : ℝ) : len (cut x t ⊓ cut y (-t)) = ∫ ω, f t ω ∂μ := by
    have huv := hS.patch.inf_mem (hS.cut_mem hx' t) (hS.cut_mem hy' (-t))
    rw [← one_mul (len _), ← h.measure_seen huv, ← integral_indicator_one (measurableSet_seen _)]
    refine integral_congr_ae ?_
    filter_upwards [(h.seen_inf (hS.cut_mem hx' t) (hS.cut_mem hy' (-t))).trans
      ((h.seen_cut hx' t).inter (h.seen_cut hy' (-t)))] with ω e
    have e' : ω ∈ seen (cut x t ⊓ cut y (-t)) ↔ t ≤ ω x ∧ -t ≤ ω y := iff_of_eq e
    simp [indicator, f, e']
  simp_rw [he]
  refine ⟨hf.integral_prod_left, ?_⟩
  have hz := hS.flat.cadd_mem hx' hy'
  rw [integral_integral_swap hf, gap_eq_sup, len_zero, sub_zero, ← one_mul (len _),
    ← h.integral (hS.sup_mem hz hS.flat.zero_mem)]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_sup hz hS.flat.zero_mem, h.ae_zero, h.ae_cadd hx' hy',
    h.ae_cap hS hx' hx, h.ae_cap hS hy' hy] with ω hsup h0 hadd cx cy
  rw [hsup, h0, hadd]
  have hf' : (fun t => f t ω) = (Icc (-ω y) (ω x)).indicator (fun _ => (1 : ℝ)) := by
    ext t; simp [f, indicator, neg_le, and_comm]
  rw [hf', setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr
    (Icc_subset_Icc (neg_le_neg cy.2) cx.2), setIntegral_const, Real.volume_real_Icc]
  simp

lemma gap_cadd_clip (x y : X) (hR : 0 ≤ R) :
    IntegrableOn (fun t => len (cut x t ⊓ cut y (-t))) (Icc (-R) R) ∧
    gap (cadd (clip x (-R) R) (clip y (-R) R)) 0 =
      ∫ t in Icc (-R) R, len (cut x t ⊓ cut y (-t)) := by
  have h : -R ≤ R := neg_le_self hR
  obtain ⟨hi, he⟩ := gap_cadd_wedge (inCap_clip x h) (inCap_clip y h)
  have eq : (fun t => len (cut (clip x (-R) R) t ⊓ cut (clip y (-R) R) (-t)))
      =ᵐ[volume.restrict (Icc (-R) R)] (fun t => len (cut x t ⊓ cut y (-t))) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [cut_clip, ite_eq_right ht.1.not_ge, ite_eq_left ht.2.le,
      ite_eq_right (neg_lt_neg ht.2).not_ge, ite_eq_left (neg_le.mp ht.1.le)]
  exact ⟨hi.congr eq, he.trans (integral_congr_ae eq)⟩

lemma cap_cadd {c d : ℝ} (hx : InCap a b x) (hy : InCap c d y) :
    InCap (a+c) (b+d) (cadd x y) := by
  constructor
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono hx.1 hy.1
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono hx.2 hy.2

lemma size_cadd_clip (hR : 0 ≤ R)
    (he : len (clip x (-R) R) + len (clip y (-R) R) = 0) :
    size (cadd (clip x (-R) R) (clip y (-R) R)) ^ 2 ≤
      8 * R * ∫ t in Icc (-R) R, len (cut x t ⊓ cut y (-t)) := by
  refine (dist_sq_cap
    (cap_cadd (inCap_clip x (neg_le_self hR)) (inCap_clip y (neg_le_self hR)))
    ⟨anchor_nonpos (by linarith), anchor_nonneg (by linarith)⟩).trans_eq ?_
  rw [d1_eq_of_len_eq (by rw [len_cadd, he, len_zero]), (gap_cadd_clip x y hR).2]
  ring

lemma clip_opposite (hop : cadd x y = 0) (hR : 0 ≤ R) :
    cadd (clip x (-R) R) (clip y (-R) R) = 0 := by
  obtain ⟨S, hS, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hS.scores
  have hb := hS.anchor_mem R
  have ha := hS.anchor_mem (-R)
  have cm {z} (hz : z ∈ S) : clip z (-R) R ∈ S := hS.sup_mem (hS.inf_mem hz hb) ha
  have ae {z} (hz : z ∈ S) :
      ∀ᵐ ω ∂μ, ω (clip z (-R) R) = max (min (ω z) R) (-R) := by
    filter_upwards [h.ae_inf hz hb, h.ae_sup (hS.inf_mem hz hb) ha, h.ae_anchor R,
      h.ae_anchor (-R)] with ω h₁ h₂ h₃ h₄
    rw [clip, h₂, h₁, h₃, h₄]
  refine h.eq_of_ae hS (hS.flat.cadd_mem (cm hx) (cm hy)) hS.flat.zero_mem ?_
  filter_upwards [h.ae_zero, h.ae_cadd hx hy, h.ae_cadd (cm hx) (cm hy), ae hx, ae hy]
    with ω h0 hop' hc hx' hy'
  rw [hop, h0] at hop'
  rw [hc, h0, hx', hy', show ω y = -ω x by linarith]
  grind

end OAI.NumberTheory.ShaFiniteness.Activation
