module

public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import OAI.NumberTheory.Langlands.DegreeAlgebra
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Elementary Lovász extension calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L]


theorem rank_countable_discont [MetricSpace L] [RankMetric L]
    {f : ℝ → L} (hf : Antitone f) : {x | ¬ ContinuousAt f x}.Countable := by
  refine (rk_mono.comp_antitone hf).countable_not_continuousAt.mono fun x hx => ?_
  exact fun h => hx (Metric.continuousAt_iff.mpr fun ε hε => by
    obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp h ε hε
    refine ⟨δ,hδ,fun y hy => ?_⟩
    obtain ⟨hl,hu⟩ := abs_lt.mp (hh hy)
    rw [dist_eq_rdist]
    rcases le_total x y with h'|h'
    · rw [rdist_of_le (hf h')]
      simpa using neg_lt_neg hl
    · rw [rdist_comm, rdist_of_le (hf h')]
      exact hu)

namespace Degree

open Langlands

variable (D E : Degree L) (F G : Score L)

/-- Upper integrability for computing the Lovász extension. Holds on all bounded
flags, and all flags if the degree is neutral. -/
def Admissible : Prop :=
  UpperIntegrable (D.layer F) volume

theorem measurable_layer : Measurable (D.layer F) := by
  let := Ranked.metricSpace L
  borelize L
  have hg : Measurable F.ge :=
    measurable_of_countable_not_continuousAt (rank_countable_discont F.ge_antitone)
  have hm : Measurable fun t : ℝ => if t ≤ 0 then D ⊤ else 0 :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  exact (D.usc.measurable.comp hg).add hm.neg

theorem Admissible.lovasz_ne_top {D : Degree L} {F} (h : D.Admissible F) :
    D.lovasz F ≠ ⊤ :=
  UpperIntegrable.eIntegral_ne_top h

theorem Neutral.layer_eq {D : Degree L} (h : D.Neutral) (t : ℝ) :
    D.layer F t = D (F.ge t) := by simp [layer, h.2]

theorem Neutral.layer_nonpos {D : Degree L} (h : D.Neutral) (t : ℝ) :
    D.layer F t ≤ 0 := (h.layer_eq ..).trans_le (h.1 _)

theorem Neutral.admissible {D : Degree L} (h : D.Neutral) :
    D.Admissible F :=
  upperIntegrable_zero.mono (D.measurable_layer F).aemeasurable
    (ae_of_all _ (h.layer_nonpos F))

theorem Neutral.lovasz_nonpos {D : Degree L} (h : D.Neutral) :
    D.lovasz F ≤ 0 :=
  (eIntegral_mono (g := fun _ => 0) (h.layer_nonpos F)).trans_eq (eIntegral_zero _)

/-- Common majorant on bounded flags. -/
theorem exists_layer_bound (a b : ℝ) :
    ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ F : Score L, F.InRange a b → ∀ t, D.layer F t ≤ ↑(g t) := by
  obtain ⟨C,hC⟩ := D.bounded
  refine ⟨(Set.Ioc (min a 0) (max b 0)).indicator (fun _ => C + |D.total|), ?_, ?_⟩
  · exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  rintro F ⟨ha,hb⟩ t
  rw [layer, ← coe_total]
  by_cases ht : t ∈ Set.Ioc (min a 0) (max b 0)
  · rw [Set.indicator_of_mem ht, EReal.coe_add, sub_eq_add_neg]
    refine add_le_add (hC _) ?_
    split
    · rw [← EReal.coe_neg]
      exact EReal.coe_le_coe_iff.mpr (neg_le_abs _)
    · rw [neg_zero]
      exact EReal.coe_nonneg.mpr (abs_nonneg _)
  rw [Set.indicator_of_notMem ht, EReal.coe_zero, EReal.sub_nonpos]
  rcases le_or_gt t (min a 0) with hl|hl
  · obtain ⟨hta, ht0⟩ := le_min_iff.mp hl
    have : F.ge t = ⊤ := top_unique <| by simpa [hta] using ha t
    rw [ite_eq_left ht0, this, coe_total]
  · have hu : max b 0 < t := not_le.mp fun h => ht ⟨hl,h⟩
    obtain ⟨htb, ht0⟩ := max_lt_iff.mp hu
    have : F.ge t = ⊥ := bot_unique <| by simpa [htb.not_ge] using hb t
    rw [ite_eq_right ht0.not_ge, this, bot]

theorem admissible_of_bounded {F : Score L} (h : F.Bounded) : D.Admissible F := by
  obtain ⟨a,b,hF⟩ := h
  obtain ⟨g,hg,hh⟩ := D.exists_layer_bound a b
  exact hg.upperIntegrable.mono (D.measurable_layer F).aemeasurable
    (ae_of_all _ (hh F hF))

theorem layer_add (t : ℝ) : (D + E).layer F t = D.layer F t + E.layer F t := by
  simp only [layer, add_apply]
  split
  · exact EReal.add_sub_add_comm (.inl D.top_ne_bot) (.inl (D.ne_top _))
  · simp

theorem Admissible.add {D E : Degree L} {F : Score L}
    (hD : D.Admissible F) (hE : E.Admissible F) :
    (D + E).Admissible F :=
  (UpperIntegrable.add hD hE).congr (ae_of_all _ fun _ => (layer_add ..).symm)

theorem lovasz_add {D E : Degree L} {F : Score L}
    (hD : D.Admissible F) (hE : E.Admissible F) :
    (D + E).lovasz F = D.lovasz F + E.lovasz F := by
  unfold lovasz
  rw [funext (layer_add D E F), eIntegral_add hD hE]

theorem layer_smul (r : ℝ≥0) (t : ℝ) :
    (r • D).layer F t = ↑(r : ℝ) * D.layer F t := by
  simp only [layer, smul_apply]
  split
  · exact (EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr r.2)
      (EReal.coe_ne_top _)).symm
  · simp

@[simp] theorem lovasz_smul (r : ℝ≥0) :
    (r • D).lovasz F = ↑(r : ℝ) * D.lovasz F := by
  unfold lovasz
  rw [funext (layer_smul D F r)]
  exact eIntegral_real_mul _ r.2 _

@[simp] theorem zero_lovasz : (0 : Degree L).lovasz F = 0 := by
  unfold lovasz
  convert eIntegral_zero volume using 2
  ext
  simp [layer]

@[simp] theorem lovasz_ind (x : L) : D.lovasz (.ind x) = D x := by
  have h : D.layer (.ind x) = (Set.Ioc 0 1).indicator (fun _ => D x) := by
    funext t
    rw [layer, Score.ge_ind]
    split
    next ht =>
      rw [EReal.sub_self (D.ne_top _) D.top_ne_bot]
      simp [ht.not_gt]
    next ht =>
      split <;> rename_i h <;> simp [not_le.mp ht, h]
  rw [lovasz, h, eIntegral_indicator_const measurableSet_Ioc]
  simp

@[simp] theorem lovasz_constant (a : ℝ) : D.lovasz (.constant a) = ↑(a * D.total) := by
  rw [lovasz]
  have hself := EReal.sub_self (D.ne_top _) D.top_ne_bot
  rcases le_total 0 a with ha|ha
  · have h : D.layer (.constant a) = (Set.Ioc 0 a).indicator (fun _ => D ⊤) := by
      funext t
      by_cases ht : t ≤ 0
      · simp [layer, ht, ht.trans ha, hself, ht.not_gt]
      by_cases hta : t ≤ a <;> simp [layer, ht, hta, not_le.mp ht]
    rw [h, eIntegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, sub_zero,
      EReal.coe_ennreal_ofReal, max_eq_left ha, EReal.coe_mul, coe_total, mul_comm]
  · have h : D.layer (.constant a) = (Set.Ioc a 0).indicator (fun _ => -D ⊤) := by
      funext t
      by_cases ht : t ≤ a
      · simp [layer, ht, ht.trans ha, hself, ht.not_gt]
      by_cases ht0 : t ≤ 0 <;> simp [layer, ht, ht0, not_le.mp ht]
    rw [h, eIntegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, zero_sub,
      EReal.coe_ennreal_ofReal, max_eq_left (neg_nonneg.mpr ha), EReal.coe_mul, coe_total,
      EReal.coe_neg, neg_mul_neg, mul_comm]

@[simp] theorem lovasz_zero : D.lovasz 0 = 0 := by simp [Score.zero_def]

theorem lovasz_scale {a : ℝ} (ha : 0 ≤ a) :
    D.lovasz (F.scale a) = ↑a * D.lovasz F := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simp [Score.scale_neg_or_zero _ (le_refl 0)]
  have hl : D.layer (F.scale a) = fun t => D.layer F (t * a⁻¹) := by
    ext t
    rw [layer, layer, Score.ge_scale _ h, ← div_eq_mul_inv]
    simp only [div_le_iff₀ h, zero_mul]
  rw [lovasz, hl, lovasz,
    ← eIntegral_map (g := fun t => t * a⁻¹)
      (D.measurable_layer F).aemeasurable (measurable_id.mul_const _).aemeasurable,
    Real.map_volume_mul_right (inv_ne_zero h.ne'), inv_inv, abs_of_pos h,
    eIntegral_smul_measure ENNReal.ofReal_ne_top, EReal.coe_ennreal_ofReal, max_eq_left ha]

theorem layer_addConst (a t : ℝ) :
    D.layer (F.addConst a) t = D.layer F (t + -a) + D.layer (.constant a) t := by
  have h : D ((Score.constant a).ge t) = if t + -a ≤ 0 then D ⊤ else 0 := by
    simp only [Score.ge_constant, ← sub_eq_add_neg, sub_nonpos]
    split
    · rfl
    · exact D.bot
  rw [layer, layer, layer, Score.ge_addConst, h, ← coe_total]
  conv_rhs => arg 2; rw [sub_eq_add_neg]
  rw [← add_assoc]
  by_cases ht : t + -a ≤ 0
  · rw [ite_eq_left ht, EReal.sub_add_cancel]; rfl
  · rw [ite_eq_right ht, sub_zero, add_zero]; rfl

theorem lovasz_addConst {F : Score L} (hF : D.Admissible F) (a : ℝ) :
    D.lovasz (F.addConst a) = D.lovasz F + ↑(a * D.total) := by
  have hu : UpperIntegrable (fun t => D.layer F (t + -a)) volume := by
    refine ⟨((D.measurable_layer F).comp (measurable_id.add_const _)).aemeasurable, ?_⟩
    rw [← lintegral_map (D.measurable_layer F).ereal_toENNReal
      (show Measurable (fun t => t + -a) from measurable_id.add_const _), map_add_right_eq_self]
    exact hF.2
  rw [← lovasz_constant, lovasz, funext (D.layer_addConst F a),
    eIntegral_add hu (D.admissible_of_bounded (Score.bounded_constant _)),
    ← eIntegral_map (g := fun t => t + -a)
      (D.measurable_layer F).aemeasurable (measurable_id.add_const _).aemeasurable,
    map_add_right_eq_self]
  rfl

variable [CutOK L]

theorem supermodular_layer (t : ℝ) :
    Supermodular (fun F => D.layer F t) := by
  intro F G
  simp only [layer, Score.ge_sup, Score.ge_inf, sub_eq_add_neg]
  rw [add_add_add_comm (D (F.ge t)), add_add_add_comm (D (F.ge t ⊔ G.ge t))]
  exact add_le_add (D.supermod ..) le_rfl

theorem lovasz_supermod {F G : Score L}
    (hF : D.Admissible F) (hG : D.Admissible G)
    (hs : D.Admissible (F ⊔ G)) (hi : D.Admissible (F ⊓ G)) :
    D.lovasz F + D.lovasz G ≤ D.lovasz (F ⊔ G) + D.lovasz (F ⊓ G) := by
  unfold lovasz
  rw [← eIntegral_add hF hG, ← eIntegral_add hs hi]
  exact eIntegral_mono fun t => D.supermodular_layer t F G

theorem Neutral.supermodular_lovasz {D : Degree L} (h : D.Neutral) :
    Supermodular D.lovasz :=
  fun _ _ => D.lovasz_supermod (h.admissible _) (h.admissible _) (h.admissible _) (h.admissible _)

end Degree
end OAI.NumberTheory.Langlands
