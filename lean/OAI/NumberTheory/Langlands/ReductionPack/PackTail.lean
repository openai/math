module

public import OAI.NumberTheory.Langlands.ReductionPack.Weighted
import OAI.NumberTheory.Langlands.FastGL
public import OAI.NumberTheory.Langlands.Reduction
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.AdelicRational

/-!
# Reduction tails from weighted packing
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ReductionPack

open _root_.MeasureTheory Filter Topology
open MGL
open scoped FastGL

open scoped ENNReal

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "T" => Multiplicative ℝ

open MeasureTheory.Measure

variable [NeZero n]

def band : Set T := Multiplicative.toAdd ⁻¹' Set.Icc (0 : ℝ) 1

lemma band_compact : IsCompact band :=
  show IsCompact (Set.Icc (0 : ℝ) 1) from isCompact_Icc

lemma volume_band : volume band = 1 := by
  change volume (Set.Icc (0 : ℝ) 1) = 1
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

lemma test {S : Set (AutoSpace n F)} (hs : MeasurableSet S) :
    ∃ f : G → ℝ≥0∞, Measurable f ∧
      ((∫⁻ g, f g ∂adelHaar n F) = spaceMeasure n F S) ∧
      ∀ g, (∑' γ, f (rat γ * g)) =
        ((toAuto ⁻¹' S) ∩ logDet ⁻¹' band).indicator (fun _ => 1) g := by
  let s : Set G := (toAuto ⁻¹' S) ∩ logDet ⁻¹' band
  have ms : MeasurableSet s := (hs.preimage measurable_toAuto).inter
    (band_compact.measurableSet.preimage continuous_logDet.measurable)
  let F' : G → ℝ≥0∞ := s.indicator (fun _ => 1)
  have mf : Measurable F' := measurable_const.indicator ms
  have inv γ g : F' (rat γ * g) = F' g := by
    classical
    simp [F', Set.indicator, s, toAuto_rat_mul]

  have lift : ∃ f : G → ℝ≥0∞, Measurable f ∧ ∀ g, (∑' γ, f (rat γ * g)) = F' g := by
    apply withRatDiscrete n F; intro _ _ _ _ _
    obtain ⟨f, hf, h⟩ := exists_eq_fiber (discreteEmbedding_rat n F).isClosedEmbedding
      count mf (qEquivariant_iff.mpr inv)
    exact ⟨f, hf, fun g => (by rw [h, lintegral_count])⟩
  obtain ⟨f, hf, h⟩ := lift
  refine ⟨f, hf, ?_, h⟩
  rw [isDQHaar_split_centered.lintegral hf]
  simp_rw [h, F']
  let p (z : G × T) := split n F z.2 * centered z.1
  have hp : Continuous p := (continuous_split.comp continuous_snd).mul
    (continuous_centered.comp continuous_fst)
  have he : p ⁻¹' s = (toAuto ⁻¹' S) ×ˢ band := by
    ext z
    have ht : toAuto (p z) = toAuto z.1 :=
      (toAuto_split_mul ..).trans (toAuto_split_mul ..)
    have hl : logDet (p z) = z.2 := by
      unfold p; rw [map_mul, logDet_split, logDet_eq_one.mpr (detNorm_centered _), mul_one]
    simp [s, ht, hl]
  change (∫⁻ g, s.indicator 1 g ∂Measure.map p _) = _
  rw [lintegral_indicator_one ms, map_apply hp.measurable ms, he, prod_prod, volume_band,
    measurePreserving_toAuto.measure_preimage hs.nullMeasurableSet, mul_one]

lemma tail_log (h : Strong n F) :
    ∃ (K : Set (FinGL n F)) (q C : ℝ), IsCompact K ∧ 0 < q ∧ 0 < C ∧
      ∀ R (S : Set (AutoSpace n F)), MeasurableSet S →
        (∀ g : G, toAuto g ∈ S → detNorm g = 1 → MGL.finite g ∈ K →
          R ≤ Real.log (height g)) →
        spaceMeasure n F S ≤ ENNReal.ofReal (C * Real.exp (-q*R)) := by
  obtain ⟨K, q, hK, hq, B, hB, h⟩ := h 1 one_pos
  obtain ⟨M, hM⟩ := (band_compact.image (continuous_log_height.comp
    ((continuous_split (n := n) (F := F)).comp continuous_inv))).bddAbove
  refine ⟨K, q, (B.toReal + 1) * Real.exp (1+q*M), hK, hq, by positivity, fun R S hs hm => ?_⟩
  obtain ⟨f, hf, he, hp⟩ := test hs
  rw [← he]
  have bound (g) (hg : MGL.finite g ∈ K) :
      (∑' γ, f (rat γ * g)) ≤ weight 1 q g * ee (1 + q*M - q*R) := by
    rw [hp]
    refine Set.indicator_apply_le' (fun hg' => ?_) (fun _ => zero_le)
    obtain ⟨hS, hband⟩ := hg'
    have hMR : R ≤ M + Real.log (height g) := calc
      _ ≤ Real.log (height (centered g)) :=
        hm _ ((toAuto_split_mul _ g).symm ▸ hS) (detNorm_centered _) (by rwa [finite_centered])
      _ ≤ _ := (log_height_mul ..).trans (add_le_add_left (hM ⟨_, hband, rfl⟩) _)

    have hL : |(logDet g).toAdd| ≤ 1 := by rw [abs_of_nonneg hband.1]; exact hband.2
    rw [weight, ← ee_add, ← show ee 0 = 1 by simp [ee]]
    exact ee_mono (by nlinarith)
  calc
    _ ≤ _ := h f hf _ bound
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, ← sub_eq_add_neg,
        ENNReal.ofReal_mul (by positivity : 0 ≤ B.toReal + 1)]
      exact mul_le_mul' ((ENNReal.ofReal_toReal hB).symm.trans_le
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))) le_rfl

def bad (K : Set (FinGL n F)) (B : ℝ) : Set (AutoSpace n F) :=
  {x | ¬ ∃ g, toAuto g = x ∧ detNorm g = 1 ∧ MGL.finite g ∈ K ∧ height g ≤ B}

lemma bad_measurable {K} (hK : IsCompact K) (B : ℝ) :
    MeasurableSet (bad (n := n) (F := F) K B) := by
  let s : Set G := {g | detNorm g = 1 ∧ MGL.finite g ∈ K ∧ height g ≤ B}
  have hc : IsClosed s := (isClosed_eq continuous_detNorm continuous_const).inter
    ((hK.isClosed.preimage continuous_finite).inter (isClosed_le continuous_height continuous_const))
  obtain ⟨t, ht, he⟩ := (isSigmaCompact_univ.of_isClosed_subset hc (Set.subset_univ _)).image
    continuous_toAuto
  have e : bad K B = (toAuto '' s)ᶜ := by ext; simp [bad, s]; grind
  rw [e, ← he]
  exact (MeasurableSet.iUnion fun i => (ht i).measurableSet).compl

public lemma Strong.tail (h : Strong n F) :
    IsFiniteMeasure (autoMeasure n F) ∧ HasReductionTail n F := by
  obtain ⟨K, q, C, hK, hq, hC, H⟩ := tail_log h
  refine ⟨⟨?_⟩, K, hK, q, hq, C, hC, fun B hB => ?_⟩
  · rw [← spaceMeasure_univ]
    exact (H 0 _ MeasurableSet.univ (fun _ _ _ _ => log_height_nonneg _)).trans_lt
      ENNReal.ofReal_lt_top
  · rw [Real.rpow_def_of_pos (by positivity : 0 < B), mul_comm (Real.log B)]
    apply H _ _ (bad_measurable hK B)
    intro g hx hd hk
    exact Real.log_le_log (by positivity)
      (le_of_not_gt fun he => hx ⟨g, rfl, hd, hk, he.le⟩)

end OAI.NumberTheory.Langlands.ReductionPack
