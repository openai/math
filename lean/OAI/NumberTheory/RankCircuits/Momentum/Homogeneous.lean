module

public import OAI.NumberTheory.RankCircuits.Momentum.Defs
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Homogeneous momentum
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- Radial mixing law for Λ. -/
def homogeneousLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).map scaleInv

@[fun_prop] lemma measurable_scaleInv : Measurable scaleInv := by
  unfold scaleInv
  fun_prop

lemma scaleInv_pos {r : ℝ} (hr : 0 < r) : 0 < scaleInv r := by
  unfold scaleInv
  positivity

lemma lt_scaleInv_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    s < scaleInv r ↔ r < scaleInv s := by
  unfold scaleInv
  rw [lt_div_iff₀ hr, lt_div_iff₀ hs, mul_comm]

lemma homogeneousLaw_tail {s : ℝ} (hs : 0 < s) :
    homogeneousLaw (Ioi s) = ENNReal.ofReal (scaleInv s) := by
  rw [homogeneousLaw, Measure.map_apply measurable_scaleInv measurableSet_Ioi,
    Measure.restrict_apply (measurableSet_Ioi.preimage measurable_scaleInv)]
  have : scaleInv ⁻¹' Ioi s ∩ Ioi 0 = Ioo 0 (scaleInv s) := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
    rw [and_comm]
    exact and_congr_right fun hr => lt_scaleInv_iff hr hs
  rw [this, volume_Ioo, sub_zero]

lemma ae_pos_homogeneousLaw : ∀ᵐ r ∂homogeneousLaw, 0 < r := by
  rw [homogeneousLaw, ae_map_iff measurable_scaleInv.aemeasurable measurableSet_Ioi]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] using fun _ hr => scaleInv_pos hr

/-- Identify comparison measure from positive-argument tails. -/
lemma eq_of_tail {μ ρ : Measure ℝ}
    (hμ : ∀ᵐ r ∂μ, 0 < r) (hρ : ∀ᵐ r ∂ρ, 0 < r)
    (hf : ∀ s, 0 < s → μ (Ioi s) < ∞)
    (he : ∀ s, 0 < s → μ (Ioi s) = ρ (Ioi s)) : μ = ρ := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have rpos n : 0 < r n := by unfold r; positivity
  have aux : Ioi 0 = ⋃ n, Ioi (r n) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    exact ⟨exists_nat_one_div_lt, fun ⟨n,h⟩ => (rpos n).trans h⟩
  rw [← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hμ,
    ← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hρ,
    aux, Measure.restrict_iUnion_congr]
  intro n
  refine Measure.ext_of_generateFrom_of_cover (borel_eq_generateFrom_Ioi ℝ)
    (countable_singleton univ) isPiSystem_Ioi (by simp) ?_ ?_ ?_
  · rintro _ rfl; simpa using (hf _ (rpos n)).ne
  · rintro _ rfl _ ⟨s, rfl⟩
    simp [Ioi_inter_Ioi, he _ ((rpos n).trans_le (le_max_right s _))]
  · rintro _ rfl; simp [he _ (rpos n)]

lemma ae_pos_smul {μ : Measure ℝ} (c : ℝ≥0∞)
    (h : ∀ᵐ r ∂μ, 0 < r) : ∀ᵐ r ∂(c • μ), 0 < r := by
  rw [ae_iff] at *
  rw [Measure.smul_apply, h, smul_zero]

lemma tail_map {μ : Measure ℝ} {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (μ.map (a * ·)) (Ioi s) = μ (Ioi (s / a)) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x; simp [div_lt_iff₀' ha]

lemma ae_pos_map {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ r ∂μ, 0 < r) : ∀ᵐ r ∂(μ.map (a * ·)), 0 < r := by
  rw [ae_map_iff (by fun_prop) measurableSet_Ioi]
  filter_upwards [h] using fun _ => mul_pos ha

instance : SFinite homogeneousLaw := by unfold homogeneousLaw; infer_instance

lemma map_homogeneousLaw {a : ℝ} (ha : 0 < a) :
    homogeneousLaw.map (a * ·) = ENNReal.ofReal a • homogeneousLaw := by
  refine eq_of_tail (ae_pos_map ha ae_pos_homogeneousLaw)
    (ae_pos_smul _ ae_pos_homogeneousLaw) ?_ ?_
  · intro s hs; rw [tail_map ha, homogeneousLaw_tail (div_pos hs ha)]; exact ENNReal.ofReal_lt_top
  · intro s hs
    rw [tail_map ha, homogeneousLaw_tail (div_pos hs ha), Measure.smul_apply,
      homogeneousLaw_tail hs, smul_eq_mul, ← ENNReal.ofReal_mul ha.le]
    congr 1
    unfold scaleInv
    field_simp

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma blend_map (μ : Measure ℝ) [SFinite μ] {f : ℝ → ℝ} (hf : Measurable f) :
    blend E (μ.map f) =
      (((stdGaussian E).prod μ).map
        (fun p : E × ℝ => f p.2 • p.1)).restrict {0}ᶜ := by
  unfold blend
  rw [← Measure.map_id (μ := stdGaussian E), Measure.map_prod_map _ _ measurable_id hf,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
  rfl

lemma blend_smul (μ : Measure ℝ) [SFinite μ] (c : ℝ≥0∞) :
    blend E (c • μ) = c • blend E μ := by
  rw [blend, Measure.prod_smul_right, Measure.map_smul, Measure.restrict_smul, blend]
  exact (by fun_prop : Measurable (fun p : E × ℝ => p.2 • p.1)).aemeasurable

lemma map_blend {a : ℝ} (ha : a ≠ 0) (μ : Measure ℝ) [SFinite μ] :
    (blend E μ).map (a • ·) = blend E (μ.map (a * ·)) := by
  rw [blend_map E _ (by fun_prop), blend]
  have h : (a • ·) ⁻¹' {(0:E)}ᶜ = {0}ᶜ := by ext; simp [ha]
  conv => lhs; rw [← h, ← Measure.restrict_map (by fun_prop) (measurableSet_singleton _).compl]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, mul_smul]

lemma Λ_eq_blend : Λ E = blend E homogeneousLaw :=
  (blend_map E _ measurable_scaleInv).symm

lemma map_Λ {a : ℝ} (ha : 0 < a) :
    (Λ E).map (a • ·) = ENNReal.ofReal a • Λ E := by
  rw [Λ_eq_blend, map_blend E ha.ne', map_homogeneousLaw ha, blend_smul]

lemma Λ_tail {s : ℝ} (hs : 0 < s) :
    Λ E {x | s < ‖x‖} =
      ENNReal.ofReal (∫ x : E, scaleInv s * ‖x‖ ∂stdGaussian E) := by
  have hm : MeasurableSet {x : E | s < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hsub : {x : E | s < ‖x‖} ⊆ {0}ᶜ := by
    intro x hx h
    change x = 0 at h
    change s < ‖x‖ at hx
    rw [h, norm_zero] at hx
    exact hs.not_gt hx
  rw [Λ, Measure.restrict_apply hm, inter_eq_self_of_subset_left hsub,
    Measure.map_apply (by fun_prop) hm,
    Measure.prod_apply (hm.preimage (by fun_prop)), ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    ext x
    rw [Measure.restrict_apply ((hm.preimage (by fun_prop)).preimage (by fun_prop)),
      ← sub_zero (scaleInv s * ‖x‖), ← volume_Ioo]
    congr 1
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    rw [and_comm]
    refine and_congr_right fun hr => ?_
    rw [norm_smul, Real.norm_of_nonneg (scaleInv_pos hr).le]
    unfold scaleInv
    rw [div_mul_eq_mul_div, lt_div_iff₀ hr, div_mul_eq_mul_div, lt_div_iff₀ hs, mul_comm s]
  · exact IsGaussian.integrable_id.norm.const_mul _
  · exact Eventually.of_forall fun x => mul_nonneg (scaleInv_pos hs).le (norm_nonneg x)

lemma Λ_tail_lt_top {s : ℝ} (hs : 0 < s) :
    Λ E {x | s < ‖x‖} < ∞ := by
  rw [Λ_tail E hs]
  exact ENNReal.ofReal_lt_top

lemma Λ_singleton_zero : Λ E {0} = 0 := by
  rw [Λ, Measure.restrict_apply (measurableSet_singleton _)]
  simp

instance : SigmaFinite (Λ E) := by
  refine ⟨⟨⟨fun n => {0} ∪ {x | 1 / ((n:ℝ) + 1) < ‖x‖}, fun _ => trivial, ?_, ?_⟩⟩⟩
  · intro n
    refine (measure_union_le _ _).trans_lt ?_
    rw [Λ_singleton_zero, zero_add]
    exact Λ_tail_lt_top _ (by positivity)
  · refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    by_cases hx : x = 0
    · exact ⟨0, Or.inl hx⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
      exact ⟨n, Or.inr hn⟩

end OAI.NumberTheory.RankCircuits.Momentum
