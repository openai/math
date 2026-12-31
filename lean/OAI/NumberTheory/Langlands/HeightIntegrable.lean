module

public import OAI.NumberTheory.Langlands.MGL.Height
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.LocalFieldReal
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Integrability of inverse powers of matrix height

Over archimedean local fields. Also for measures other than Haar, e.g.
counting suitably discrete sets, provided small translated compact
sets have bounded measure.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands
open _root_.MeasureTheory Metric Module Filter
set_option autoImplicit false

section Packing
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure X} [SigmaFinite μ]

open scoped ENNReal

lemma integrable_packing {c : X → E} (hc : Measurable c) (hone : ∀ x, 1 ≤ ‖c x‖)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (h : ∀ y, μ {x | y ∈ ball (c x) ‖c x‖⁻¹} ≤ C) :
    ∃ n : ℕ, Integrable (fun x ↦ ‖c x‖⁻¹ ^ n) μ := by
  let ν : Measure E := Measure.addHaar
  let d := finrank ℝ E
  let n := d + 1
  let w (y : E) := (3 * (1 + ‖y‖)⁻¹) ^ n
  have hw : Integrable w ν := by
    have i : Integrable _ ν := integrable_one_add_norm (E := E)
      (show (finrank ℝ E : ℝ) < n by exact_mod_cast Nat.lt_succ_self d)
    refine (i.const_mul (3 ^ n)).congr (.of_forall fun y ↦ ?_)
    simp only [w, Real.rpow_neg (by positivity : 0 ≤ 1+‖y‖), Real.rpow_natCast, mul_pow, inv_pow]
  let f x := (ball (c x) ‖c x‖⁻¹).indicator (fun _ ↦ ENNReal.ofReal (‖c x‖⁻¹ ^ n))
  have fm : Measurable (Function.uncurry f) := by
    refine Measurable.indicator (s := {p | dist p.2 (c p.1) < ‖c p.1‖⁻¹})
      (f := fun p : X × E ↦ ENNReal.ofReal (‖c p.1‖⁻¹ ^ n)) (by fun_prop)
      (measurableSet_lt (by fun_prop) (by fun_prop))
  have hp x : 0 < ‖c x‖ := zero_lt_one.trans_le (hone x)
  have bound : (∫⁻ x, ∫⁻ y, f x y ∂ν ∂μ) < ⊤ := by
    rw [lintegral_lintegral_swap fm.aemeasurable]
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (w y) * C ∂ν := by
        apply lintegral_mono
        intro y
        apply le_trans _ (mul_le_mul_right (h y) _)
        have hm : MeasurableSet {x | y ∈ ball (c x) ‖c x‖⁻¹} :=
          measurableSet_lt (measurable_const.dist hc) hc.norm.inv
        rw [← lintegral_indicator_const hm]
        apply lintegral_mono
        intro x
        dsimp only [f]
        by_cases hy : y ∈ ball (c x) ‖c x‖⁻¹
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show x ∈ {x | y ∈ ball (c x) ‖c x‖⁻¹} from hy)]
          apply ENNReal.ofReal_le_ofReal
          unfold w
          apply pow_le_pow_left₀ (by positivity)
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (hp x) (by positivity)]
          rw [mem_ball, dist_eq_norm] at hy
          linarith [norm_sub_norm_le y (c x), inv_le_one_of_one_le₀ (hone x), hone x]
        · rw [Set.indicator_of_notMem hy]; exact bot_le
      _ < ⊤ := by
        rw [lintegral_mul_const' _ _ hC.ne]
        exact ENNReal.mul_lt_top hw.lintegral_lt_top hC
  refine ⟨n+d, (by fun_prop : Measurable (fun x ↦ ‖c x‖⁻¹ ^ (n+d))).aestronglyMeasurable, ?_⟩
  have hb : ν (ball 0 1) ≠ 0 := (measure_ball_pos ν _ zero_lt_one).ne'
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => by positivity)]
  suffices (∫⁻ x, ENNReal.ofReal (‖c x‖⁻¹ ^ (n+d)) ∂μ) * ν (ball 0 1) < ⊤ from
    lt_top_iff_ne_top.mpr fun he => this.ne (by rw [he, ENNReal.top_mul hb])
  rw [← lintegral_mul_const' _ _ (measure_ball_lt_top ..).ne]
  apply lt_of_eq_of_lt _ bound
  apply lintegral_congr
  intro x
  dsimp [f]
  rw [lintegral_indicator_const measurableSet_ball, ν.addHaar_ball_of_pos _ (inv_pos.mpr (hp x)),
    pow_add, ENNReal.ofReal_mul (by positivity), mul_assoc]

end Packing

namespace MGL

open scoped Matrix.Norms.Elementwise
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

def center (g : MGL n K) := (g.val, localHeight g)

lemma norm_center (g : MGL n K) : ‖center g‖ = localHeight g := by
  rw [center, Prod.norm_def]
  dsimp only
  rw [Real.norm_of_nonneg (localHeight_nonneg _), max_eq_right (norm_le_localHeight _)]

lemma near_center (g h : MGL n K)
    (hd : dist (center h) (center g) ≤ (localHeight g)⁻¹ + (localHeight h)⁻¹) :
    ‖(g⁻¹ * h).val‖ ≤ 1 + n * 4 := by
  rw [dist_eq_norm] at hd
  have ht := norm_sub_norm_le (center g) (center h)
  rw [norm_center, norm_center, norm_sub_rev] at ht
  have ht' : localHeight g ≤ 3 * localHeight h := by
    linarith [inv_le_one_of_one_le₀ (one_le_localHeight g),
      inv_le_one_of_one_le₀ (one_le_localHeight h), one_le_localHeight h]
  have he : ‖h.val - g.val‖ ≤ ‖center h - center g‖ :=
    le_max_left _ _
  have e : (g⁻¹ * h).val = (1 : MGL n K).val + (g⁻¹).val * (h.val - g.val) := by
    rw [mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, add_sub_cancel]
  rw [e]
  refine (norm_add_le ..).trans (add_le_add (by simpa using norm_le_localHeight (1 : MGL n K)) ?_)
  apply (sup_norm_mul_le ..).trans
  rw [Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul (norm_le_localHeight _) (he.trans hd)
    (norm_nonneg _) (localHeight_nonneg _)).trans
  rw [localHeight_inv, mul_add, mul_inv_cancel₀ (localHeight_pos g).ne']
  have : localHeight g * (localHeight h)⁻¹ ≤ 3 := by
    rwa [← div_eq_mul_inv, div_le_iff₀ (localHeight_pos h)]
  linarith

variable [LocalFld K] [IsArch K] [MeasurableSpace K] [BorelSpace K]

public lemma integrable_localHeight_of_bound (μ : Measure (MGL n K)) [SigmaFinite μ]
    (hm : ∀ s : Set (MGL n K), IsCompact s → ∃ c < ⊤, ∀ g, μ ((g * ·) ⁻¹' s) ≤ c) :
    ∃ d : ℕ, Integrable (fun g ↦ (localHeight g)⁻¹ ^ d) μ := by
  have hc : Continuous (center (n := n) (K := K)) :=
    Units.continuous_val.prodMk continuous_localHeight
  obtain ⟨c,hc',hb⟩ := hm _ (isCompact_localHeight_le (1 + n * 4))
  simp_rw [← norm_center]
  have : BorelSpace (Matrix (Fin n) (Fin n) K × ℝ) := inferInstance
  refine @integrable_packing _ _ _ _ _ _ _ this _ _ _ hc.measurable
    (fun x => by simp [norm_center, one_le_localHeight]) _ hc' ?_
  intro y
  simp_rw [norm_center, mem_ball]
  rcases Set.eq_empty_or_nonempty {x : MGL n K | dist y x.center < x.localHeight⁻¹}
    with he|⟨g,hg⟩
  · rw [he, measure_empty]; exact bot_le
  apply le_trans _ (hb g⁻¹)
  apply measure_mono
  intro h hh
  change dist y _ < _ at hg hh
  change localHeight (g⁻¹ * h) ≤ _
  rw [localHeight_le_iff, mul_inv_rev, inv_inv]
  have d := dist_triangle (center h) y (center g)
  rw [dist_comm _ y] at d
  refine ⟨le_add_of_nonneg_right (by positivity), near_center _ _ (by linarith), near_center _ _ ?_⟩
  rw [dist_comm]; linarith

public lemma integrable_localHeight (μ : Measure (MGL n K)) [μ.IsHaarMeasure] :
    ∃ d : ℕ, Integrable (fun g ↦ (localHeight g)⁻¹ ^ d) μ := by
  apply integrable_localHeight_of_bound μ
  exact fun s hs => ⟨_,hs.measure_lt_top, fun g => (measure_preimage_mul μ g s).le⟩

end MGL
end OAI.NumberTheory.Langlands
