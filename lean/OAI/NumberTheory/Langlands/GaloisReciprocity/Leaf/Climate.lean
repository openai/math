module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Air
public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughLocal
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel
import OAI.NumberTheory.Langlands.ContactBox
import OAI.NumberTheory.Langlands.PlacePt.ContactMeasurable

/-!
The finite portion uses contacts from rational finite places,
while at infinity we use a compact-place evaluation at full level;
then project off one.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open MeasureTheory.Langlands

open _root_.MeasureTheory ArithmeticIntersections FundamentalCurve TimeGroup LieQuotient Tiles Angular
open scoped ENNReal

variable [EnoughLocal]

variable {B : Base} {T : Tower B} {q : LieQuotient T.K} {c : Backdrop T}

variable [B.Valid] [B.R.NeutralTensor] [T.Valid]

private def star : Place ℚ := .infinite default

private def label := Place.ratEquiv star

private abbrev here (B : Base) [B.Valid] := B.compact label

variable (T) in
private def point (e : (here B).Eval) : PlacePt T.K :=
  ((Tower.Level.full : T.Level).compactPt label e).asPlacePt

private theorem point_star (e : (here B).Eval) : (point T e).rational = star := by
  rw [PlacePt.rational_eq_label]
  change Place.ratEquiv.symm ((Tower.Level.full : T.Level).compactPt label e).label = _
  rw [Tower.Level.label_compactPt, label, Equiv.symm_apply_apply]

private theorem point_prob : placeProb T.K star = (here B).law.map (point T) := by
  trans (Tower.Level.full : T.Level).compactLaw label
  · exact T.placeProb_eq_compactLaw star
  exact Tower.Level.compactLaw_eq_map (T := T) .full label

variable (T) in
private def rain : Measure (TimeGroup T.K) :=
  Measure.sum fun v : FinPlace ℚ => contactAt T.K v

private theorem rain_sum {f : TimeGroup T.K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂lambda (Wave.omega T.K) =
    ∫⁻ z, f z ∂rain T +
      ∫⁻ e, ∫⁻ z, f z ∂(point T e).contact ∂(here B).law := by
  have hm : Measurable (fun x : PlacePt T.K => ∫⁻ z, f z ∂x.contact) :=
    PlacePt.measurable_lintegral_contact (hf.comp measurable_snd)
  have hp : Continuous (point T) :=
    Tower.Level.continuous_compactPt label (L := Tower.Level.full)
  rw [WaveContact.lambda_eq_sum, lintegral_sum_measure, Place.tsum_rat, rain,
    lintegral_sum_measure, ← lintegral_map hm hp.measurable, ← point_prob,
    ← PlacePt.lintegral_contactAt star hf]; rfl

private def restrictTo (q : LieQuotient T.K) (μ : Measure (TimeGroup T.K)) :=
  mapOffOne (map q.proj) μ

private theorem split (f : Profile c.sky.G) :
    f.fee (total c) = f.fee (restrictTo c.q (rain T)) +
      ∫⁻ e, f.fee (restrictTo c.q (point T e).contact) ∂(here B).law := by
  let g := ({1} : Set c.sky.Z)ᶜ.indicator (fun z => ENNReal.ofReal (f z))
  have hs := (measurableSet_singleton (1 : c.sky.Z)).compl
  have hg : Measurable g := f.measurable.ennreal_ofReal.indicator hs
  have hm : Measurable (map c.q.proj : TimeGroup T.K → c.sky.Z) :=
    (map_continuous _).measurable
  have eq (μ) : f.fee (restrictTo c.q μ) = ∫⁻ z, g (map c.q.proj z) ∂μ := by
    rw [← lintegral_map hg hm, restrictTo, mapOffOne, mapOrZero_eq_map hm.aemeasurable]
    exact (lintegral_indicator hs _).symm
  have h : total c = restrictTo c.q (lambda (Wave.omega T.K)) :=
    (Tower.push c.q).lambda_eq.symm
  rw [h]; simp_rw [eq]
  exact rain_sum (hg.comp hm)

omit [B.R.NeutralTensor] in
private theorem radius_le (h : q ≤ c.q) (μ : Measure (TimeGroup T.K)) (M : ℝ) :
    restrictTo c.q μ (radius h M) ≤ μ (boxTail q.proj 1 (Real.exp (-M))) := by
  have hs : MeasurableSet (radius h M) := measurableSet_boxTail ..
  have hm : Measurable (map c.q.proj : TimeGroup T.K → c.sky.Z) :=
    (map_continuous _).measurable
  rw [restrictTo, mapOffOne, mapOrZero_eq_map hm.aemeasurable]
  calc
    _ ≤ μ.map (map c.q.proj) (radius h M) := Measure.restrict_le_self _
    _ ≤ _ := by
      rw [Measure.map_apply hm hs]
      apply measure_mono
      intro z hz
      refine ⟨hz.1, ?_⟩
      have eq : map (projOfLE h) (map c.q.proj z) = map q.proj z :=
        Prod.ext rfl (projOfLE_proj h _)
      rw [← eq]; exact hz.2

private theorem bounds (q : LieQuotient T.K) :
    ∃ C ≥ 0, ∀ {M : ℝ}, 1 ≤ M →
      rain T (boxTail q.proj 1 (Real.exp (-M))) ≤ ENNReal.ofReal C ∧
      ∀ e, (point T e).contact (boxTail q.proj 1 (Real.exp (-M))) ≤
        ENNReal.ofReal (C * M) := by
  obtain ⟨A,ha,ha'⟩ := contact_arch_boxTail q.proj 1 default
  let k := rain T (kernelTail q.proj 1)
  have hk : k < ∞ := by
    rw [show k = _ from Measure.sum_apply _ (measurableSet_kernelTail ..)]
    exact tsum_contact_kernelTail ..
  refine ⟨2*A + k.toReal, by positivity, fun {M} hm => ⟨?_, fun e => ?_⟩⟩
  · apply le_trans (measure_mono (boxTail_subset _ _ (Real.exp_pos _).le))
    exact (ENNReal.ofReal_toReal hk.ne).ge.trans (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left (by positivity)))
  · rw [PlacePt.contact_apply _ (measurableSet_boxTail ..) (conj_mem_boxTail _ _ _), point_star]
    apply (ha' _ (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith))).trans
    apply ENNReal.ofReal_le_ofReal
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    rw [add_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm 2, mul_assoc]
    gcongr
    linarith

private theorem localLaw (c : Backdrop T) (A : T.Atlas) [A.Valid] [A.Unit]
    (e : (here B).Eval) :
    Contact.OverlapLaw (restrictTo c.q (point T e).contact) 1
      (e.tapeOverlap (here B).canSpec (c.seat A).l) := by
  have h := (Tower.Level.lie c.q).overlapLaw (A.isTape.lie c.q) label e
  rw [Tower.Level.contact_eq_contactOn, A.mult] at h
  exact h

public theorem climate (q : LieQuotient T.K)
    (hg : ∀ v : B.R.Place, v.canSpec.Good) :
    ∃ C ≥ 0, ∀ {c : Backdrop T} (h : q ≤ c.q), Nonempty (Air h C) := by
  obtain ⟨C,hc,hc'⟩ := bounds q
  refine ⟨C,hc,fun {c} h => ⟨{
    nn := hc
    v := here B
    weight := HaveCompact.weight B label
    rat := HaveLevelContact.ratContact B _
    good := hg _
    arch := fun e => restrictTo c.q (point T e).contact
    walk := fun e => orbit c (point T e)
    walks := fun e => ⟨_,⟨_,point_star e⟩,rfl⟩
    supported := ?_
    overlapLaw := localLaw c
    arch_bound := fun e _ hm => (radius_le h _ _).trans ((hc' hm).2 e)
    finite := restrictTo c.q (rain T)
    finite_bound := fun hm => (radius_le h _ _).trans (hc' hm).1
    sum := split
  }⟩⟩
  intro e
  exact ((point T e).good_contactOn c.q.proj).ae_mem.mono fun z hz u => by
    change u⁻¹ * (u * z) ∈ (point T e).DOn c.q.proj
    rwa [inv_mul_cancel_left]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
