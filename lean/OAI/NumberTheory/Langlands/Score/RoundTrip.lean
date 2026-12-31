module

public import OAI.NumberTheory.Langlands.Normalized
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.ScoreCutLimit

/-!
# Strict cuts and units for score laws

Both endpoint conventions for
scored flags, cf. P1 measurements vs ambient and P7 wave-ranks.
-/

public section

namespace OAI.NumberTheory.Langlands.Score

open Filter Set Topology
open scoped RankMetric

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Every decreasing right-continuous strict cut family is represented
uniquely. No excluded-score or continuity-set caveat. -/
theorem gt_roundtrip [MetricSpace L] [RankMetric L] (f : ℝ → L) :
    (∃! F : Score L, F.gt = f) ↔
      Antitone f ∧
      (∀ t, Tendsto f (𝓝[>] t) (𝓝 (f t))) ∧
      Tendsto f atBot (𝓝 ⊤) ∧ Tendsto f atTop (𝓝 ⊥) := by
  constructor
  · rintro ⟨F, rfl, -⟩
    exact ⟨F.gt_antitone, F.tendsto_gt_right, F.tendsto_gt_atBot, F.tendsto_gt_atTop⟩
  · rintro ⟨anti, right, lo, hi⟩
    let F := ofAntitone f anti
      (tendsto_nhds_unique (tendsto_atBot_iSup anti) lo)
      (tendsto_nhds_unique (tendsto_atTop_iInf anti) hi)
    have hF : F.gt = f := by
      funext t
      rw [gt_ofAntitone]
      exact tendsto_nhds_unique (tendsto_nhdsGT_iSup anti t) (right t)
    exact ⟨F, hF, fun G hG => ext_gt (congrFun (Eq.trans hG hF.symm))⟩

/-- Closed-closed formula with inner non-strict comparison (P7 AR2sum). -/
theorem ge_add_AR2 (F G : Score L) (x : ℝ) :
    (F + G).ge x =
      ⨅ a < x, ⨆ p : ℝ × ℝ, ⨆ (_ : a ≤ p.1 + p.2), (F.ge p.1 ⊓ G.ge p.2) := by
  rw [ge_eq_iInf_gt]
  apply le_antisymm
  · apply iInf₂_mono
    intro a _
    rw [gt_add]
    exact iSup₂_le fun p hp => le_iSup₂_of_le p hp.le le_rfl
  · refine le_iInf₂ fun a ha => ?_
    rw [gt_add]
    obtain ⟨b, hab, hb⟩ := exists_between ha
    exact iInf₂_le_of_le b hb (iSup₂_le fun p hp =>
      le_iSup₂_of_le p (lt_of_lt_of_le hab hp) le_rfl)

namespace RoundTrip

open _root_.MeasureTheory

/-- Dictionary at the flag pair `F, G` (apply in particular to self-pair).
The `expect`, `product`, `mad`, `rms` identities use Lean's totalization
(uninterpreted here when integrals do not converge);
separate statements give convergence under appropriate hypotheses.
Assertions in `.real` include finiteness as stipulated in `finite` and
by marginal equations. `rms` in raw units = root integrated square,
similarly other statistics raw. -/
structure Laws (F G : Score L) (mass : L → ℝ) (μ ν : Measure ℝ)
    (π : Measure (ℝ × ℝ)) (expect product mad rms : ℝ) : Prop where
  finite : IsFiniteMeasure π
  total : π.real univ = mass ⊤
  fst : π.map Prod.fst = μ
  snd : π.map Prod.snd = ν
  closed (s t : ℝ) : π.real (Ici s ×ˢ Ici t) = mass (F.ge s ⊓ G.ge t)
  strict (s t : ℝ) : π.real (Ioi s ×ˢ Ioi t) = mass (F.gt s ⊓ G.gt t)
  tail (s : ℝ) : μ.real (Ici s) = mass (F.ge s)
  tail' (s : ℝ) : μ.real (Ioi s) = mass (F.gt s)
  range (a b : ℝ) : F.InRange a b ↔ ∀ᵐ x ∂μ, a ≤ x ∧ x ≤ b
  lOne : F.L1 ↔ Integrable (fun x => x) μ
  lTwo : F.L2 ↔ Integrable (fun x => x ^ 2) μ
  expect_eq : expect = ∫ x, x ∂μ
  mad_eq : mad = ∫ p, |p.1 - p.2| ∂π
  product_eq : product = ∫ p, p.1 * p.2 ∂π
  rms_nonneg : 0 ≤ rms
  rms_eq : rms ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂π
  mad_ok : F.L1 → G.L1 → Integrable (fun p => |p.1 - p.2|) π
  product_ok : F.L2 → G.L2 → Integrable (fun p => p.1 * p.2) π
  left_ok : F.L1 → G.Bounded → Integrable (fun p => p.1 * p.2) π
  right_ok : F.Bounded → G.L1 → Integrable (fun p => p.1 * p.2) π
  rms_ok : F.L2 → G.L2 → Integrable (fun p => (p.1 - p.2) ^ 2) π

theorem raw (F G : Score L) :
    Laws F G rk F.law G.law (F.pairLaw G)
      F.mean (F.pair G) (F.d1 G) (F.d2 G) := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  exact {
    finite := by rw [← law_pairGrid]; infer_instance
    total := pairLaw_real_univ ..
    fst := by rw [← law_pairGrid]; exact rf.law.symm
    snd := by rw [← law_pairGrid]; exact rg.law.symm
    closed := pairLaw_real_Ici_prod_Ici F G
    strict s t := by
      rw [← law_pairGrid, ← rf.cut_gt, ← rg.cut_gt,
        ← (F.pairGrid G).cut_inter (rf.event_gt _) (rg.event_gt _),
        Grid.rk_cut _ ((rf.event_gt _).inter (rg.event_gt _))]
      rfl
    tail := law_real_Ici F
    tail' := law_real_Ioi F
    range _ _ := ae_mem_iff.symm
    lOne := Iff.rfl
    lTwo := Iff.rfl
    expect_eq := rfl
    mad_eq := rfl
    product_eq := rfl
    rms_nonneg := Real.sqrt_nonneg _
    rms_eq := Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
    mad_ok u v := by
      rw [← law_pairGrid]
      exact ((rf.integrable u).sub (rg.integrable v)).abs
    product_ok := by rw [← law_pairGrid]; exact rf.integrable_mul rg
    left_ok := by rw [← law_pairGrid]; exact rf.integrable_mul_right rg
    right_ok := by rw [← law_pairGrid]; exact rf.integrable_mul_left rg
    rms_ok u v := by
      rw [← law_pairGrid]
      exact ((rf.memLp u).sub (rg.memLp v)).integrable_sq
  }

theorem prob (pos : 0 < rk (⊤ : L)) (F G : Score L) :
    Laws F G nrk F.nlaw G.nlaw (F.npairLaw G)
      F.nmean (F.npair G) (F.nd1 G) (F.nd2 G) := by
  have h := raw F G
  have h₁ : ENNReal.ofReal (rk (⊤ : L))⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr pos)).ne'
  exact {
    finite := inferInstance
    total := by rw [npairLaw_real, h.total]; rfl
    fst := by rw [npairLaw, Measure.map_smul _ measurable_fst.aemeasurable, h.fst]; rfl
    snd := by rw [npairLaw, Measure.map_smul _ measurable_snd.aemeasurable, h.snd]; rfl
    closed := npairLaw_real_Ici_prod_Ici F G
    strict s t := by rw [npairLaw_real, h.strict]; rfl
    tail := nlaw_real_Ici F
    tail' := nlaw_real_Ioi F
    range _ _ := by
      rw [h.range, nlaw, ae_iff, ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero]
      exact (or_iff_right h₁).symm
    lOne := (integrable_smul_measure h₁ ENNReal.ofReal_ne_top).symm
    lTwo := (integrable_smul_measure h₁ ENNReal.ofReal_ne_top).symm
    expect_eq := nmean_eq_integral ..
    mad_eq := nd1_eq_integral ..
    product_eq := npair_eq_integral ..
    rms_nonneg := nd2_nonneg ..
    rms_eq := nd2_sq_eq_integral ..
    mad_ok u v := (h.mad_ok u v).smul_measure ENNReal.ofReal_ne_top
    product_ok u v := (h.product_ok u v).smul_measure ENNReal.ofReal_ne_top
    left_ok u v := (h.left_ok u v).smul_measure ENNReal.ofReal_ne_top
    right_ok u v := (h.right_ok u v).smul_measure ENNReal.ofReal_ne_top
    rms_ok u v := (h.rms_ok u v).smul_measure ENNReal.ofReal_ne_top
  }

theorem nd1_strict {F G : Score L} (hf : F.L1) (hg : G.L1) :
    Integrable (fun t => nrdist (F.gt t) (G.gt t)) volume ∧
    F.nd1 G = ∫ t, nrdist (F.gt t) (G.gt t) := by
  have eq : (fun t => rdist (F.ge t) (G.ge t) / rk (⊤ : L)) =ᵐ[volume]
      fun t => nrdist (F.gt t) (G.gt t) := by
    filter_upwards [F.ae_ge_eq_gt, G.ae_ge_eq_gt] with t ht hu
    rw [ht, hu]; rfl
  refine ⟨((integrable_rdist_ge hf hg).div_const _).congr eq, ?_⟩
  rw [← integral_congr_ae eq, integral_div, ← d1_eq_integral]
  rfl

theorem law_map (F : Score L) (φ : ℝ → ℝ) (hm : Monotone φ) :
    (F.map φ hm).law = F.law.map φ :=
  (F.realizes.map φ hm).law

theorem law_map2 (F G : Score L) (φ : ℝ × ℝ → ℝ)
    (hm : Monotone φ) (hc : Continuous φ) :
    (F.map2 G φ hm).law = (F.pairLaw G).map φ := by
  rw [← law_pairGrid]
  exact ((F.realizes_fst G).map2 (F.realizes_snd G) φ hm hc).law

end RoundTrip
end OAI.NumberTheory.Langlands.Score
