module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Pay
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.MeasureTheory.Langlands.Accrues
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Layering fees
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fee

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {S : Static} {X : Screen S} (p : Fee X) {A B : Alphabet}

theorem total_degree (A : Alphabet) : (p.degree A).total = -p.total := by
  apply EReal.coe_injective
  rw [Degree.coe_total, EReal.coe_neg, ← p.bill_top (A := A), bill, neg_neg]

@[simp] theorem pay_ind (x : X.Cut A) : p.pay (.ind x) = p.bill x := by
  simp [pay, bill]

@[simp] theorem pay_constant (a : ℝ) :
    p.pay (Score2.constant a : X.Flag A) = ↑(a * p.total : ℝ) := by
  rw [pay, Score2.toScore_constant, Degree.lovasz_constant, total_degree, mul_neg,
    EReal.coe_neg, neg_neg]

@[simp] theorem pay_zero : p.pay (0 : X.Flag A) = 0 := by
  simp [pay]

theorem pay_scale (F : X.Flag A) {a : ℝ} (ha : 0 ≤ a) :
    p.pay (F.scale a) = ↑a * p.pay F := by
  rw [pay, pay, Score2.toScore_scale, Degree.lovasz_scale _ _ ha, mul_neg]

@[simp] theorem pay_run (f : Port A B) (F : X.Flag A) :
    p.pay (X.run f F) = p.pay F := by
  unfold pay Degree.lovasz
  congr 2
  ext t
  rw [Degree.layer, Degree.layer, Rack.ge_run, degree_push, ← Degree.coe_total,
    ← Degree.coe_total, total_degree, total_degree]

theorem pay_accrues {F : X.Flag A} (h : F.Bounded) :
    Accrues volume (fun t => -(p.degree A).layer F t) (p.pay F) :=
  Accrues.of_upper ((p.degree A).admissible_of_bounded h)

theorem pay_ne_bot {F : X.Flag A} (h : F.Bounded) : p.pay F ≠ ⊥ :=
  (p.pay_accrues h).ne_bot

theorem pay_addConst {F : X.Flag A} (h : F.Bounded) (a : ℝ) :
    p.pay (F.addConst a) = p.pay F + ↑(a * p.total : ℝ) := by
  have ad := (p.degree A).admissible_of_bounded h
  rw [pay, pay, Score2.toScore_addConst, Degree.lovasz_addConst _ ad, EReal.neg_add,
    total_degree, mul_neg, EReal.coe_neg, sub_eq_add_neg, neg_neg]
  · exact .inr (EReal.coe_ne_top _)
  · exact .inr (EReal.coe_ne_bot _)

private theorem neg_layer (F : X.Flag A) (t : ℝ) :
    -(p.degree A).layer F t = p.bill (F.ge t) -
      ↑(if t ≤ 0 then p.total else (0 : ℝ)) := by
  rw [Degree.layer, bill]
  split
  · rw [← p.bill_top (A := A), bill, sub_eq_add_neg,
      EReal.neg_add]
    all_goals simp
  · simp

theorem pay_accrues' {F : X.Flag A} (h : F.Bounded) :
    Accrues volume (fun t => p.bill (F.ge t) -
      ↑(if t ≤ 0 then p.total else (0 : ℝ))) (p.pay F) :=
  (p.pay_accrues h).congr_ae (ae_of_all _ (p.neg_layer F))

theorem measurable_bill (F : X.Flag A) : Measurable (fun t => p.bill (F.ge t)) := by
  have hm := ((p.degree A).measurable_layer F).neg
  have hc : Measurable (fun t : ℝ => (↑(if t ≤ 0 then p.total else 0) : EReal)) :=
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).coe_real_ereal
  convert hm.add hc using 1
  ext t
  change _ = -(p.degree A).layer F t + _
  rw [neg_layer]
  rw [EReal.sub_add_cancel]

/-- Toll: integrate bills without signing across a range. -/
theorem toll_accrues {F : X.Flag A} {R b : ℝ} (h : F.InRange (-R) b) :
    Accrues (volume.restrict (Set.Ioc (-R) b))
      (fun t => p.bill (F.ge t)) (p.toll R F) := by
  -- combine lower constant
  let c : X.Flag A := Score2.constant (-R)
  have h₁ := p.pay_accrues' (show F.Bounded from ⟨_, _, h⟩)
  have h₂ := p.pay_accrues' (show c.Bounded from Score.bounded_constant _)
  let g := fun t => p.bill (F.ge t)
  let g₀ := (Set.Ioc (-R) b).indicator g
  have hg := Accrues.of_nonneg (μ := volume)
    (f := g₀) ((p.measurable_bill F).indicator measurableSet_Ioc).aemeasurable
    (ae_of_all _ fun t => Set.indicator_nonneg (fun _ _ => p.bill_nonneg _) t)
  have e (t) : g₀ t + p.bill (c.ge t) = g t := by
    dsimp [c, g₀]
    split
    next ht =>
      have htop : F.ge t = ⊤ := top_unique (by simpa [ht] using h.1 t)
      simp [ht.not_gt, g, htop]
    next ht =>
      rw [bill_bot, add_zero]
      by_cases hb : t ≤ b
      · exact Set.indicator_of_mem (show t ∈ Set.Ioc (-R) b from ⟨not_le.mp ht, hb⟩) _
      · have hbot : F.ge t = ⊥ := bot_unique (by simpa [hb] using h.2 t)
        simp [hb, g, hbot]
  have eq : eIntegral volume g₀ + p.pay c = p.pay F := by
    rw [← h₁.eq, ← ((Accrues.of_lower hg.lower).add h₂).eq]
    apply eIntegral_congr_ae
    refine ae_of_all _ fun t => ?_
    dsimp only
    rw [sub_eq_add_neg, ← add_assoc, e]
    rfl
  refine ⟨(Accrues.of_nonneg (p.measurable_bill F).aemeasurable
    (ae_of_all _ (fun _ => p.bill_nonneg _))).lower, ?_⟩
  rw [toll, ← eq, add_assoc]
  rw [show c = Score2.constant (-R) from rfl, pay_constant, ← EReal.coe_add,
    neg_mul, neg_add_cancel, EReal.coe_zero, add_zero]
  exact (eIntegral_indicator measurableSet_Ioc _).symm

theorem toll_nonneg {F : X.Flag A} {R b : ℝ} (h : F.InRange (-R) b) :
    0 ≤ p.toll R F :=
  (p.toll_accrues h).nonneg fun _ => p.bill_nonneg _

@[simp] theorem toll_run (f : Port A B) (R : ℝ) (F : X.Flag A) :
    p.toll R (X.run f F) = p.toll R F := by simp [toll]

theorem pay_nonneg (h : p.total = 0) (F : X.Flag A) : 0 ≤ p.pay F := by
  have hn : (p.degree A).Neutral := ⟨p.nonpos, by rw [← Degree.coe_total, total_degree, h,
    neg_zero, EReal.coe_zero]⟩
  exact EReal.neg_nonneg.mpr (hn.lovasz_nonpos F)

@[simp] theorem pay_play (D : S.Flag A) :
    p.pay (X.play D) = ↑(D.mean * p.total : ℝ) := by
  let f := fun t => rk (D.ge t) - if t ≤ 0 then (1 : ℝ) else 0
  have h : Integrable f ∧ D.mean = ∫ t, f t := by
    simpa using Score.mean_by_layer D.l2.l1
  have e : (p.degree A).layer (X.play D) = fun t => ↑(f t * (-p.total) : ℝ) := by
    ext t
    apply neg_injective
    rw [p.neg_layer, Screen.ge_play, bill_st, mul_neg, EReal.coe_neg, neg_neg]
    simp [f, sub_mul, ite_mul]
  rw [pay, Degree.lovasz, e, eIntegral_coe (h.1.mul_const _), integral_mul_const,
    ← h.2, mul_neg, EReal.coe_neg, neg_neg]

theorem bill_integral_le_toll {F : X.Flag A} {R b : ℝ} (h : F.InRange (-R) b)
    {s : Set ℝ} (hs : MeasurableSet s) (hs' : s ⊆ Set.Ioc (-R) b) :
    eIntegral (volume.restrict s) (fun t => p.bill (F.ge t)) ≤ p.toll R F := by
  rw [← (p.toll_accrues h).eq, ← eIntegral_indicator hs,
    ← eIntegral_indicator measurableSet_Ioc]
  apply eIntegral_mono
  intro t
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hs' ht)]
  · rw [Set.indicator_of_notMem ht]
    exact Set.indicator_nonneg (fun _ _ => p.bill_nonneg _) _

theorem exists_bill_le {F : X.Flag A} {R b : ℝ} (h : F.InRange (-R) b) (hr : -R < b)
    {r : ℝ} (le : p.toll R F ≤ ↑((b+R) * r : ℝ)) :
    ∃ t ∈ Set.Ioc (-R) b, p.bill (F.ge t) ≤ ↑r := by
  have hp : 0 < b + R := by linarith
  apply (p.toll_accrues h).exists_le
  · simpa [Measure.restrict_eq_zero] using hp
  · exact ae_restrict_mem measurableSet_Ioc
  · simpa [Real.volume_real_Ioc, max_eq_left hp.le] using le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fee
