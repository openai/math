module

public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Crossing formula

Squared distance integrates crossing gaps over all pairs of levels.
This immediately proves contraction and approximate contraction from
pairwise gap comparisons.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands.Score

variable {L M : Type*}
  [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M]
  {F G : Score L} {F' G' : Score M}

def crossing (F G : Score L) : ENNReal :=
  ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gap (F.ge (max p.1 p.2)) (G.ge (min p.1 p.2)))
    ∂(volume.prod volume)

private theorem crossing_eq {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
    {D : Grid Ω L} {f g : Ω → ℝ} (hf : D.Realizes F f) (hg : D.Realizes G g) :
    F.crossing G = ∫⁻ w, ENNReal.ofReal (f w - g w) ^ 2 ∂D.law := by
  let E : Set ((ℝ × ℝ) × Ω) := {p | max p.1.1 p.1.2 ≤ f p.2} \
    {p | min p.1.1 p.1.2 ≤ g p.2}
  have hm : MeasurableSet E :=
    (measurableSet_le (measurable_fst.fst.max measurable_fst.snd)
      (hf.meas.comp measurable_snd)).diff
    (measurableSet_le (measurable_fst.fst.min measurable_fst.snd)
      (hg.meas.comp measurable_snd))
  trans ((volume.prod volume).prod D.law) E
  · rw [Measure.prod_apply hm]
    refine lintegral_congr fun p => ?_
    rw [← hf.cut_ge, ← hg.cut_ge, D.gap_cut (hf.event_ge _) (hg.event_ge _),
      ofReal_measureReal]
    rfl
  · rw [Measure.prod_apply_symm hm]
    refine lintegral_congr fun w => ?_
    have he : (fun p => (p, w)) ⁻¹' E = Ioc (g w) (f w) ×ˢ Ioc (g w) (f w) := by
      ext p
      simp only [E, mem_preimage, mem_sdiff, mem_ofPred_eq, not_le, lt_min_iff, max_le_iff,
        mem_prod, mem_Ioc]
      tauto
    rw [he, Measure.prod_prod, Real.volume_Ioc, pow_two]

theorem d2_sq_crossing [CutOK L] (hf : F.L2) (hg : G.L2) :
    ENNReal.ofReal (F.d2 G ^ 2) = F.crossing G + G.crossing F := by
  let rf := F.realizes_fst G
  let rg := F.realizes_snd G
  have hi : Integrable (fun p => (p.1 - p.2) ^ 2) (F.pairGrid G).law :=
    ((rf.memLp hf).sub (rg.memLp hg)).integrable_sq
  rw [crossing_eq rf rg, crossing_eq rg rf, ← lintegral_add_left (by fun_prop),
    d2_sq_eq_integral, ← law_pairGrid, ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun _ => sq_nonneg _)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.2 p.1 with h|h
  · rw [ENNReal.ofReal_pow (sub_nonneg.mpr h),
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_pow (by decide), add_zero]
  · rw [sub_sq_comm, ENNReal.ofReal_pow (sub_nonneg.mpr h),
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_pow (by decide), zero_add]

variable {c B δ : ℝ}

theorem crossing_le
    (h : ∀ s t : ℝ, s ≤ t → gap (F'.ge t) (G'.ge s) ≤ c * gap (F.ge t) (G.ge s)) :
    F'.crossing G' ≤ ENNReal.ofReal c * F.crossing G := by
  unfold crossing
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [← ENNReal.ofReal_mul' (gap_nonneg ..)]
  exact ENNReal.ofReal_le_ofReal (h _ _ (min_le_max ..))

theorem crossing_le_add (hc : 0 ≤ c) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hf : F' ≤ constant B) (hg : constant (-B) ≤ G')
    (h : ∀ s t : ℝ, -B < s → t ≤ B → s ≤ t →
      gap (F'.ge t) (G'.ge s) ≤ c * gap (F.ge t) (G.ge s) + δ) :
    F'.crossing G' ≤ ENNReal.ofReal c * F.crossing G + ENNReal.ofReal (4 * B ^ 2 * δ) := by
  let D := Ioc (-B) B ×ˢ Ioc (-B) B
  have hd : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  have hd' : ∫⁻ p, D.indicator (fun _ => ENNReal.ofReal δ) p ∂(volume.prod volume)
      = ENNReal.ofReal (4 * B ^ 2 * δ) := by
    rw [lintegral_indicator hd, setLIntegral_const]
    unfold D
    rw [Measure.prod_prod, Real.volume_Ioc, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul hδ]
    congr 1; ring
  unfold crossing
  rw [← hd', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ (measurable_const.indicator hd)]
  refine lintegral_mono fun p => ?_
  rcases le_or_gt (min p.1 p.2) (-B) with hlo|hlo
  · have hh := hg (min p.1 p.2)
    rw [ge_constant, ite_eq_left hlo, top_le_iff] at hh
    simp [hh, gap]
  rcases lt_or_ge B (max p.1 p.2) with hhi|hhi
  · have hh := hf (max p.1 p.2)
    rw [ge_constant, ite_eq_right hhi.not_ge, le_bot_iff] at hh
    simp [hh, gap]
  have hp : p ∈ D :=
    ⟨⟨hlo.trans_le (min_le_left ..), le_trans (le_max_left ..) hhi⟩,
      ⟨hlo.trans_le (min_le_right ..), le_trans (le_max_right ..) hhi⟩⟩
  rw [indicator_of_mem hp, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add (mul_nonneg hc (gap_nonneg ..)) hδ]
  exact ENNReal.ofReal_le_ofReal (h _ _ hlo hhi (min_le_max ..))

variable [CutOK L] [CutOK M]

theorem d2_sq_le_of_gap (hc : 0 ≤ c) (hf : F.L2) (hg : G.L2)
    (hf' : F'.L2) (hg' : G'.L2)
    (h₁ : ∀ s t : ℝ, s ≤ t → gap (F'.ge t) (G'.ge s) ≤ c * gap (F.ge t) (G.ge s))
    (h₂ : ∀ s t : ℝ, s ≤ t → gap (G'.ge t) (F'.ge s) ≤ c * gap (G.ge t) (F.ge s)) :
    F'.d2 G' ^ 2 ≤ c * F.d2 G ^ 2 := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul hc, d2_sq_crossing hf hg, d2_sq_crossing hf' hg', mul_add]
  exact add_le_add (crossing_le h₁) (crossing_le h₂)

theorem d2_sq_le_of_gap_add (hc : 0 ≤ c) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hf : F.L2) (hg : G.L2) (hf' : F'.InRange (-B) B) (hg' : G'.InRange (-B) B)
    (h₁ : ∀ s t : ℝ, -B < s → t ≤ B → s ≤ t →
      gap (F'.ge t) (G'.ge s) ≤ c * gap (F.ge t) (G.ge s) + δ)
    (h₂ : ∀ s t : ℝ, -B < s → t ≤ B → s ≤ t →
      gap (G'.ge t) (F'.ge s) ≤ c * gap (G.ge t) (F.ge s) + δ) :
    F'.d2 G' ^ 2 ≤ c * F.d2 G ^ 2 + 8 * B ^ 2 * δ := by
  have hfl : F'.L2 := Bounded.l2 ⟨_, _, hf'⟩
  have hgl : G'.L2 := Bounded.l2 ⟨_, _, hg'⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hc,
      show 8 * B ^ 2 * δ = 4 * B ^ 2 * δ + 4 * B ^ 2 * δ by ring,
      ENNReal.ofReal_add (by positivity) (by positivity), d2_sq_crossing hf hg,
      d2_sq_crossing hfl hgl, mul_add, add_add_add_comm]
  exact add_le_add (crossing_le_add hc hB hδ hf'.2 hg'.1 h₁)
    (crossing_le_add hc hB hδ hg'.2 hf'.1 h₂)

theorem d2_sq_le_of_ge_rdist (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hf : F.InRange (-B) B) (hg : G.InRange (-B) B)
    (h : ∀ t, -B < t → t ≤ B → rdist (F.ge t) (G.ge t) ≤ δ) :
    F.d2 G ^ 2 ≤ 8 * B ^ 2 * δ := by
  have hfl : F.L2 := Bounded.l2 ⟨_, _, hf⟩
  rw [← zero_add (8 * _ * _), ← zero_mul (F.d2 F ^ 2)]
  apply d2_sq_le_of_gap_add le_rfl hB hδ hfl hfl hf hg
  · intro s t hs ht hst
    rw [zero_mul, zero_add]
    exact le_trans (gap_anti_right (G.ge_antitone hst) _)
      ((le_add_of_nonneg_right (gap_nonneg ..)).trans (h t (hs.trans_le hst) ht))
  · intro s t hs ht hst
    rw [zero_mul, zero_add]
    exact le_trans (gap_anti_right (F.ge_antitone hst) _)
      ((le_add_of_nonneg_left (gap_nonneg ..)).trans (h t (hs.trans_le hst) ht))

end OAI.NumberTheory.Langlands.Score
