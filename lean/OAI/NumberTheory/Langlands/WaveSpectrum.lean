module

public import OAI.NumberTheory.Langlands.TimeMode.ModeDual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Inputs from P1 for the construction of exact waves
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory
open scoped Real

namespace TimeMode

variable {G : Type*} [Group G] [TopologicalSpace G]
  (M : UDual G → Measure ℝ) (p : TimeMode G)

lemma dim_pos_real : 0 < (p.dim : ℝ) := by exact_mod_cast p.dim_pos

lemma weight_pos : 0 < p.orbitCard * (p.dim : ℝ) / 2 := by
  have : 0 < (p.orbitCard : ℝ) := by exact_mod_cast p.orbitCard_pos
  exact div_pos (mul_pos this p.dim_pos_real) (by norm_num)

lemma cost_pos_iff : 0 < p.cost M ↔ 0 < (M p.1).real {p.2} :=
  (mul_pos_iff_of_pos_left p.weight_pos).trans
    (mul_pos_iff_of_pos_left (div_pos p.dim_pos_real (by positivity)))

end TimeMode

namespace FundamentalCurve

variable {G : Type*} [Group G] [TopologicalSpace G] (M : UDual G → Measure ℝ)

/-- Spectrum properties used to construct exact waves. -/
structure WaveSpectrum : Prop where
  locallyFinite (ρ) : IsLocallyFiniteMeasure (M ρ)
  decay (ρ) : Integrable (fun t => ((1 + |t|)⁻¹) ^ 2) (M ρ)
  summable (ρ) (c) : Summable (fun t : (M ρ).support => ((t.val - c)⁻¹) ^ 2)
  countable (ρ) : (M ρ).support.Countable
  costly (p : TimeMode G) : p.2 ∈ (M p.1).support ↔ 0 < p.cost M
  predicted_dual (p : TimeMode G) : p.dual.predicted M = p.predicted M
  gap : (TimeMode.triv G).cost M = 0

theorem WaveSpectrum.cost_dual {M} (h : WaveSpectrum M) (p : TimeMode G) :
    p.dual.cost M = p.cost M := by
  rw [TimeMode.cost, TimeMode.cost, p.orbitCard_dual, p.dim_dual, h.predicted_dual]

open Set Filter

private lemma summable_support (μ : Measure ℝ)
    {a : ℝ} (ha : 0 < a) (mass : ∀ t ∈ μ.support, a ≤ μ.real {t})
    (hi : Integrable (fun t => ((1 + |t|)⁻¹)^2) μ) :
    μ.support.Countable ∧ ∀ c, Summable (fun t : μ.support => ((t.val - c)⁻¹) ^ 2) := by
  let f (t : ℝ) := ((1 + |t|)⁻¹)^2
  have hs : Summable (fun t : μ.support => f t) := by
    refine summable_of_sum_le (c := (∫ t, f t ∂μ) / a) (fun t => sq_nonneg _) fun s => ?_
    rw [le_div_iff₀' ha, Finset.mul_sum]
    calc
      _ ≤ ∑ t ∈ s, ∫ x in {(t.val)}, f x ∂μ := by
        apply Finset.sum_le_sum
        intro t _
        rw [integral_singleton, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (mass t t.prop) (sq_nonneg _)
      _ ≤ _ := by
        rw [← integral_biUnion_finset]
        · exact setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _)
        · exact fun _ _ => measurableSet_singleton _
        · exact fun i _ j _ h => disjoint_singleton.mpr fun e => h (Subtype.ext e)
        · exact fun _ _ => hi.integrableOn
  constructor
  · have hh : (univ : Set (μ.support)).Countable := hs.countable_support.mono
      (fun t _ => show f t ≠ 0 by unfold f; positivity)
    exact countable_coe_iff.mp (countable_univ_iff.mp hh)
  · intro c
    apply (hs.mul_left ((2:ℝ)^2)).of_norm_bounded_eventually
    have he : 0 < ((2 + 2*|c|)⁻¹)^2 := by positivity
    filter_upwards [hs.tendsto_cofinite_zero.eventually (gt_mem_nhds he)] with t ht
    change ((1 + |t.val|)⁻¹)^2 < ((2 + 2*|c|)⁻¹)^2 at ht
    rw [sq_lt_sq₀ (by positivity) (by positivity), inv_lt_inv₀ (by positivity) (by positivity)] at ht
    have h0 : 1 + |t.val| ≤ 2 * |t.val - c| := by linarith [abs_sub_abs_le_abs_sub t.val c]
    rw [Real.norm_eq_abs, abs_pow, abs_inv]
    unfold f
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith [abs_nonneg t.val])
      (by positivity), one_mul]
    exact h0

open ArithmeticIntersections

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

private lemma scalar_mode (hs : IsSpectrum S h) :
    modeMeasure S h 1 = spectralMeasure S 1 1 := by
  have hc : traceCoeff h (1 : UDual G) = 1 := by
    funext q
    have := hs.prob q.1
    have : IsProbabilityMeasure ((h q.1).map (fun g => g ^ q.2.val)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    simp [traceCoeff_eq_charMoment, charMoment]
  simp [modeMeasure, poleCoeff, hc]

theorem waveSpectrum (hs : IsSpectrum S h) : WaveSpectrum (modeMeasure S h) := by
  have decay (ρ) : Integrable (fun t => ((1 + |t|)⁻¹)^2) (modeMeasure S h ρ) := by
    convert (hs.pair ρ).growth.integrable_neg_rpow_log (by norm_num : (1 : ℝ) < 2) using 1
    ext
    rw [Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]
  have dim (ρ : UDual G) : 0 < (ρ.dim : ℝ) := TimeMode.dim_pos_real (ρ, 0)
  have pos (ρ) : 0 < 2 * π / ((ρ : UDual G).dim : ℝ) :=
    div_pos (by positivity) (dim ρ)
  have atom (ρ) (t) (ht : t ∈ (modeMeasure S h ρ).support) :
      2 * π / ρ.dim ≤ (modeMeasure S h ρ).real {t} :=
    (div_le_iff₀' (dim _)).mpr (hs.mass ρ t ht)
  have costly (p : TimeMode G) :
      p.2 ∈ (modeMeasure S h p.1).support ↔ 0 < p.cost (modeMeasure S h) := by
    rw [TimeMode.cost_pos_iff]
    refine ⟨fun ht => (pos _).trans_le (atom _ _ ht), fun ht => ?_⟩
    obtain ⟨_, rfl, ht'⟩ := Measure.nonempty_inter_support_of_pos
      (ENNReal.toReal_pos_iff.mp ht).1
    exact ht'
  refine {
    locallyFinite := fun ρ => (hs.pair ρ).growth.isLocallyFiniteMeasure
    decay := decay
    summable := fun ρ => (summable_support _ (pos ρ) (atom _) (decay _)).2
    countable := fun ρ => (summable_support _ (pos ρ) (atom _) (decay _)).1
    costly := costly
    predicted_dual := fun p => ?_
    gap := ?_ }
  · unfold TimeMode.predicted
    rw [p.dim_dual, ← hs.reflection p.1 p.dual.1 (fun g => by
      rw [p.dual_fst, UDual.char_dual]; exact (p.1.urep.char_inv g).symm)]
    rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      p.dual_snd, show (fun x => -x) ⁻¹' {-p.2} = {p.2} by ext; simp]
    rfl
  · refine le_antisymm ?_ ((TimeMode.triv G).cost_nonneg _)
    rw [← not_lt, ← costly, TimeMode.triv_fst, TimeMode.triv_snd, scalar_mode hs]
    exact hs.scalar.gap

end FundamentalCurve
end OAI.NumberTheory.Langlands
