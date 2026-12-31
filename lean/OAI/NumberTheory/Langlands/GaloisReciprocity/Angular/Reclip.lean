module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.FeeClip
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.GaloisReciprocity.Defect
import OAI.NumberTheory.Langlands.Degree.LovaszUSC
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.Analysis.Langlands.Growth.Tropical
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Clipping a score with a signed payment bound

Near a top cut the fee is bounded below in terms of the remaining rank —
a Hölder slope bound. This uniformly controls the negative tail of fees.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Langlands

open _root_.MeasureTheory Real

variable {S : Static} {X : Screen S} {f : Fee X} {A : Alphabet}

/-- A Hölder bound near the top of a fee's domain.
The slot has positive mass. -/
structure Slope (f : Fee X) (C : ℝ) : Prop where
  rank : X.rank = 1
  nonneg : 0 ≤ C
  bound {A : Alphabet} (x : X.Cut A) :
    (↑(f.total - C * (1-rk x)^((3:ℝ)/4)) : EReal) ≤ f.bill x

namespace Slope

open MeasureTheory.Langlands

private def tail (t : ℝ) : ℝ :=
  (Set.Ici 1).indicator (fun u => u ^ ((-3:ℝ)/2)) (1-t)

private lemma tail_nonneg (t : ℝ) : 0 ≤ tail t :=
  Set.indicator_nonneg (fun _ hu => rpow_nonneg (zero_le_one.trans hu) _) _

private lemma accrues (a : ℝ) :
    Accrues volume (fun t => ↑(a * tail t)) ↑(a * 2) := by
  have hi : Integrable tail := by
    unfold tail
    rw [integrable_comp_sub_left, integrable_indicator_iff measurableSet_Ici,
      integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have he : ∫ t, tail t = 2 := by
    unfold tail
    rw [integral_sub_left_eq_self, integral_indicator measurableSet_Ici,
      integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  simpa [integral_const_mul, he] using Accrues.coe (hi.const_mul a)

variable {C D : ℝ} {x : X.Flag A}

private lemma tail_bound (hx : dist x 0 ≤ D) (hr : X.rank = 1) (hD : 1 ≤ D)
    {t : ℝ} (ht : t ≤ 0) :
    (1-rk (x.ge t)) ^ ((3:ℝ)/4) ≤ (100 * D^2) * tail t := by
  let R := x.law.real (Set.Iio t)
  have e : x.law.real Set.univ = 1 := by simp [hr]
  have he : 1-rk (x.ge t) = R := by
    rw [← Score.law_real_Ici, ← e, ← measureReal_compl measurableSet_Ici, Set.compl_Ici]
  have hi : Integrable (fun u : ℝ => u^2) x.law := x.l2
  have hR : R * (1-t)^2 ≤ 2 * (1 + dist x 0 ^ 2) := by
    calc
      _ = ∫ u, (Set.Iio t).indicator (fun _ => (1-t)^2) u ∂x.law := by
        rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul]
      _ ≤ ∫ u, 2 * (1 + u^2) ∂x.law := by
        refine integral_mono ((integrable_const _).indicator measurableSet_Iio)
          (((integrable_const _).add hi).const_mul _) (fun u => ?_)
        by_cases hu : u < t
        · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hu)]
          nlinarith [sq_nonneg (1+t)]
        · rw [Set.indicator_of_notMem (mt Set.mem_Iio.mp hu)]
          positivity
      _ = _ := by
        rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const,
          ← Score.pair_self_eq_integral, e, one_smul, ← pairing_self, Score2.pairing_eq]
  have ht' : 1 ≤ 1-t := by linarith
  rw [he, tail, Set.indicator_of_mem (Set.mem_Ici.mpr ht')]
  tropical [ht', hR, hx, dist_nonneg (x := x) (y := 0), hD,
    show 0 ≤ R from measureReal_nonneg]

/-- Reclip a bounded score, charging only in terms of its norm. -/
lemma reclip (h : Slope f C) (hx : dist x 0 ≤ D) (hD : 1 ≤ D) (hb : x.Bounded)
    {R : ℝ} (hR : 0 ≤ R) :
    f.pay (x.clip (-R) R) ≤ f.pay x + ↑(C * (100 * D^2) * 2 : ℝ) := by
  have hcl : (x.clip (-R) R).Bounded :=
    (x.inRange_clip (by linarith)).bounded
  apply (f.pay_accrues' hcl).mono ((f.pay_accrues' hb).add (accrues _))
  intro t
  have hc := h.nonneg
  have ht := tail_nonneg t
  simp only [Score2.toScore_clip, Score.ge_clip]
  rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
  apply add_le_add_left
  split
  next hn =>
    have he := h.bound (x.ge t)
    rw [Fee.bill_top]
    apply le_trans _ (add_le_add_left he _)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hi := tail_bound hx h.rank hD (hn.trans (neg_nonpos.mpr hR))
    linarith [mul_le_mul_of_nonneg_left hi hc]
  split
  · exact le_add_of_nonneg_right (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [Fee.bill_bot]
    exact f.bill_nonneg _

lemma clipped_of_bounded (h : Slope f C) (hx : dist x 0 ≤ D) (hD : 1 ≤ D)
    (hb : x.Bounded) {cost : ℝ} (hp : f.pay x ≤ ↑cost) :
    Clipped f x (cost + C * (100 * D^2) * 2) := by
  intro _ hR
  rw [EReal.coe_add]
  exact (h.reclip hx hD hb hR).trans (add_le_add_left hp _)

lemma total_le (h : Slope f C) : f.total ≤ C := by
  simpa [-EReal.coe_sub] using h.bound (⊥ : X.Cut finiteKit.unit)

end Slope

lemma abs_mean {X : Rack} (x : X.Flag A) : |x.mean| ≤ dist x 0 := by
  let y : X.Flag A := Score2.constant 1
  have hy (z : X.Flag A) : pairing z y = z.mean := by
    simp [y, Score2.pairing_eq, Score.pair_constant]
  have hb : dist y 0 ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [← pairing_self, hy]
    simpa [y] using X.rank_le_one
  rw [← hy]
  exact (abs_pairing_le x y).trans (mul_le_of_le_one_right dist_nonneg hb)

lemma size_clip {X : Rack} (x : X.Flag A) {R : ℝ} (hR : 0 ≤ R) :
    dist (x.clip (-R) R) 0 ≤ dist x 0 := by
  have h : (0 : X.Flag A).clip (-R) R = 0 := by
    apply Score2.ext
    funext t
    simp only [Score2.toScore_clip, Score2.toScore_zero, Score.ge_clip,
      Score.zero_def, Score.ge_constant]
    split_ifs <;> first | rfl | linarith
  simpa only [h] using Score2.dist_clip_clip_le x 0 (-R) R

lemma clipped_play (f : Fee X) (x : S.Flag A) : Clipped f (X.play x) (dist x 0 * f.total) := by
  intro R hR
  have e : (X.play x).clip (-R) R = X.play (x.clip (-R) R) := by
    apply Score2.ext
    funext t
    simp only [Score2.toScore_clip, Score.ge_clip, Screen.ge_play]
    split_ifs <;> simp
  rw [e, Fee.pay_play, EReal.coe_le_coe_iff]
  apply mul_le_mul_of_nonneg_right _ f.total_nonneg
  exact (abs_mean _).trans (size_clip x hR) |>.trans' (le_abs_self _)

open _root_.Filter Topology

variable {x y : X.Flag A} {a b : ℝ}

lemma Clipped.lim {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {z : ι → X.Flag A} (ht : Tendsto z l (𝓝 x)) (h : ∀ᶠ i in l, Clipped f (z i) a) :
    Clipped f x a := by
  intro R hR
  have ht' := ((Score2.continuous_clip (-R) R).tendsto _).comp ht
  have hu (z : X.Flag A) : (z.clip (-R) R).InRange (-R) R :=
    z.inRange_clip (by linarith)
  unfold Fee.pay
  rw [EReal.neg_le]
  refine le_trans ?_ ((f.degree A).limsup_lovasz_le_of_inRange
    (fun _ ↦ hu _) (hu _) ht')
  refine le_limsup_of_frequently_le ?_
  refine h.frequently.mono (fun i hi ↦ ?_)
  exact EReal.neg_le.mp (hi R hR)

lemma dist_sum_le {R : Rack} (x y x' y' : R.Flag A) :
    dist (x+y) (x'+y') ≤ dist x x' + dist y y' := by
  simpa only [Score2.coneAdd_eq] using dist_coneAdd_le x y x' y'

lemma size_add {R : Rack} (x y : R.Flag A) :
    dist (x+y) 0 ≤ dist x 0 + dist y 0 := by simpa using dist_sum_le x y 0 0

lemma Clipped.add {C D : ℝ} (hx : Clipped f x a) (hy : Clipped f y b)
    (hs : Slope f C) (hD : 1 ≤ D) (hxy : dist x 0 + dist y 0 ≤ D) :
    Clipped f (x+y) (a+b + C * (100 * D^2) * 2) := by
  have ht := (x.tendsto_clip tendsto_neg_atTop_atBot tendsto_id).coneAdd
    (y.tendsto_clip tendsto_neg_atTop_atBot tendsto_id)
  simp only [id_eq, Score2.coneAdd_eq] at ht
  apply Clipped.lim ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  have hb (z : X.Flag A) : (z.clip (-r) r).Bounded :=
    (z.inRange_clip (by linarith)).bounded
  refine hs.clipped_of_bounded ?_ hD ((hb x).add (hb y)) ?_
  · exact (size_add _ _).trans ((add_le_add (size_clip x hr) (size_clip y hr)).trans hxy)
  · rw [EReal.coe_add]
    exact (f.pay_add_le (hb x) (hb y)).trans (add_le_add (hx _ hr) (hy _ hr))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
