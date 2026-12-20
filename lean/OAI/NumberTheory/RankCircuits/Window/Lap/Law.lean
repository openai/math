module

public import OAI.NumberTheory.RankCircuits.Window.Lap.Exponential
public import OAI.NumberTheory.RankCircuits.Window.Thin.Lift

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Lap

/-- Choose like- or unlike-mark profile. -/
def profiles (f g : ℝ → ℝ) (a b : Bool) : ℝ → ℝ :=
  if a = b then f else g

def cut (U D : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if 100 < x ∧ x ≤ U then f x else -D

def score (t U D : ℝ) (f : ℝ → ℝ) := ∫ x, cut U D f x ∂expo t

variable {f g : ℝ → ℝ} {U D : ℝ}

lemma measurable_cut (hf : Continuous f) : Measurable (cut U D f) :=
  Measurable.ite measurableSet_Ioc hf.measurable measurable_const

lemma bounded_cut (U D : ℝ) (hf : Continuous f) : ∃ C, ∀ x, |cut U D f x| ≤ C := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := 100) (b := U)).bddAbove_image hf.abs.continuousOn
  refine ⟨max b |-D|, fun x => ?_⟩
  unfold cut
  split
  · rename_i h
    exact le_max_of_le_left (hb ⟨x, ⟨h.1.le, h.2⟩, rfl⟩)
  · exact le_max_right ..

lemma intable_cut (hf : Continuous f) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (cut U D f) μ := by
  obtain ⟨C,h⟩ := bounded_cut U D hf
  exact intable_c (measurable_cut hf).aestronglyMeasurable C h

private lemma mixture {α : Type*} [MeasurableSpace α] (G : α × α → ℝ)
    (hi : ∀ μ : Measure (α × α), [IsFiniteMeasure μ] → Integrable G μ)
    (h : ∀ ρ : Measure α, [IsProbabilityMeasure ρ] → ∫ z, G z ∂ρ.prod ρ ≤ 0)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∫ z, G z ∂μ.prod μ) + (∫ z, G z ∂μ.prod ν) +
    ((∫ z, G z ∂ν.prod μ) + (∫ z, G z ∂ν.prod ν)) ≤ 0 := by
  have : IsProbabilityMeasure ((2:ENNReal)⁻¹ • (μ+ν)) := by
    constructor
    simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  specialize h ((2:ENNReal)⁻¹ • (μ+ν))
  rw [Measure.prod_smul_right, Measure.prod_smul_left, integral_smul_measure,
    integral_smul_measure, smul_eq_mul, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,
    Measure.add_prod, Measure.prod_add, Measure.prod_add,
    integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _),
    integral_add_measure (hi _) (hi _)] at h
  linarith

lemma law_test (hf : Continuous f) (hg : Continuous g)
    (h : LawBound (patchScore U D (profiles f g)))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    score s U D f + score t U D f +
      2 * (s/(s+t) * score s U D g + t/(s+t) * score t U D g) ≤ 0 := by
  let G (z : (Bool × ℝ) × Bool × ℝ) :=
    cut U D (profiles f g z.1.1 z.2.1) |z.1.2-z.2.2|
  have hi (μ : Measure _) [IsFiniteMeasure μ] : Integrable G μ := by
    unfold G profiles
    simp_rw [apply_ite (cut U D), ite_apply]
    obtain ⟨C,hC⟩ := bounded_cut U D hf
    obtain ⟨B,hB⟩ := bounded_cut U D hg
    exact intable_c (Measurable.aestronglyMeasurable (Measurable.ite
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))
      ((measurable_cut hf).fun_comp (by fun_prop))
      ((measurable_cut hg).fun_comp (by fun_prop)))) (max C B) (by
        intro z; split
        · exact le_max_of_le_left (hC _)
        · exact le_max_of_le_right (hB _))
  let L a t : Measure (Bool × ℝ) := (expo t).map (Prod.mk a)
  have hp (a : Bool) {u} (hu : 0 < u) : IsProbabilityMeasure (L a u) := by
    have := prob hu
    infer_instance
  have eq {u v} (hu : 0 < u) (hv : 0 < v) (a b : Bool) :
      ∫ z, G z ∂(L a u).prod (L b v) =
        u/(u+v) * score u U D (profiles f g a b) +
        v/(v+u) * score v U D (profiles f g a b) := by
    have := prob hu
    have := prob hv
    have := hp a hu
    have := hp b hv
    have hl a t : MeasurePreserving (Prod.mk a) (expo t) (L a t) := ⟨by fun_prop, rfl⟩
    have hm := (hl a u).prod (hl b v)
    rw [← int_map hm G (hi _).aestronglyMeasurable]
    exact int_distance hu hv (cut U D (profiles f g a b))
      (hm.integrable_comp_of_integrable (hi _))
  have := hp false hs
  have := hp true ht
  have hh := mixture G hi (fun ρ _ => h ρ (hi _)) (L false s) (L true t)
  have half {x : ℝ} (hx : 0 < x) : x/(x+x) = 1/2 := by field_simp; ring
  rw [eq hs hs, eq hs ht, eq ht hs, eq ht ht,
    half hs, half ht, add_comm t s] at hh
  simp only [profiles, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] at hh
  linarith only [hh]

lemma law_rank (hf : Continuous f)
    (h : LawBound (patchScore U D (profiles f f)))
    {t : ℝ} (ht : 0 < t) : score t U D f ≤ 0 := by
  have hh := law_test hf hf h ht ht
  rw [show t/(t+t) = 1/2 by field_simp; ring] at hh
  linarith

end Lap

end OAI.NumberTheory.RankCircuits.Window
