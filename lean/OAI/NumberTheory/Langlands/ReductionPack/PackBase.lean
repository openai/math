module

public import OAI.NumberTheory.Langlands.ReductionPack.Weighted
import OAI.NumberTheory.Langlands.FastGL
import OAI.NumberTheory.Langlands.CompactOne
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.AdelicRational
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rank-one packing by compactness modulo center
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ReductionPack

open _root_.MeasureTheory Filter Topology
open MGL

open scoped ENNReal
open scoped FastGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "T" => Multiplicative ℝ

lemma ee_integral {b : ℝ} (hb : 0 < b) (a : ℝ) :
    (∫⁻ t : T, ee (a - b * |t.toAdd|)) ≠ ∞ := by
  have hi : Integrable (fun t : ℝ => Real.exp (-b * |t|)) := by
    rw [← integrableOn_univ, ← (Set.Iic_union_Ioi : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ)]
    exact IntegrableOn.union
      ((integrableOn_exp_mul_Iic hb 0).congr_fun
        (fun t ht => by rw [abs_of_nonpos ht, neg_mul_neg]) measurableSet_Iic)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).congr_fun
        (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi)
  have hi' : Integrable (fun t : ℝ => Real.exp (a - b * |t|)) := by
    simpa only [sub_eq_add_neg, Real.exp_add, neg_mul] using hi.const_mul (Real.exp a)
  exact hi'.lintegral_lt_top.ne

lemma split_bound : ∃ B : ℝ, 0 < B ∧
    ∀ t, Real.log (height (split n F t)) ≤ B * (|t.toAdd| + 1) := by
  let f (x : ℝ) := Real.log (height (split n F (Multiplicative.ofAdd x)))
  have hc : Continuous f := continuous_log_height.comp continuous_split
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image hc |>.bddAbove

  let B := max A 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have ha x y : f (x+y) ≤ f x + f y := by
    unfold f
    rw [show Multiplicative.ofAdd (x+y) = Multiplicative.ofAdd x * Multiplicative.ofAdd y from rfl, map_mul]
    apply log_height_mul
  have hm (m : ℕ) {y : ℝ} (hy : |y| ≤ 1) : f (m*y) ≤ B*m := by
    induction m with
    | zero => simp [f]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, mul_add, mul_one]
      exact (ha _ _).trans (add_le_add ih
        ((hA ⟨_, abs_le.mp hy, rfl⟩).trans (le_max_left ..)))
  refine ⟨B, hB, fun t => ?_⟩
  let x := t.toAdd
  let m := ⌊|x|⌋₊ + 1
  have em : (m : ℝ) = ⌊|x|⌋₊ + 1 := Nat.cast_add_one _
  have pm : (0 : ℝ) < m := by rw [em]; positivity
  calc
    _ = f ((m:ℝ)*(x/m)) := by rw [mul_div_cancel₀ _ pm.ne']; rfl
    _ ≤ B*m := hm _ (by
      rw [abs_div, abs_of_pos pm, div_le_one pm, em]
      exact (Nat.lt_floor_add_one _).le)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [em]; gcongr; apply Nat.floor_le; positivity) hB.le

variable [NeZero n]

lemma dq_bound (f : G → ℝ≥0∞) (hf : Measurable f) {b : T → ℝ≥0∞}
    (h : ∀ t g, detNorm g = 1 →
      ∃ γ, ∑' δ, f (rat δ * (split n F t * (rat γ * g))) ≤ b t) :
    ∫⁻ g, f g ∂adelHaar n F ≤ (∫⁻ t, b t) * autoMeasure n F Set.univ := by
  let P g := ∑' γ, f (rat γ * g)
  have pm : Measurable P :=
    Measurable.tsum fun _ => hf.comp (measurable_const.mul measurable_id)
  have pi γ g : P (rat γ * g) = P g := by
    unfold P
    simp_rw [← mul_assoc, ← map_mul]
    exact (Equiv.mulRight γ).tsum_eq (fun δ => f (rat δ * g))
  have pb t g : P (split n F t * centered g) ≤ b t := by
    obtain ⟨γ, hγ⟩ := h t _ (detNorm_centered g)
    rw [(split_commute ..).left_comm] at hγ
    exact (pi ..).symm.trans_le hγ
  let z (p : G × T) := split n F p.2 * centered p.1
  have hm : Measurable z := (continuous_split.measurable.comp measurable_snd).mul
    (continuous_centered.measurable.comp measurable_fst)

  rw [isDQHaar_split_centered.lintegral hf]
  change (∫⁻ g, P g ∂Measure.map z _) ≤ _
  rw [lintegral_map pm hm,
    lintegral_prod (fun p => P (z p)) (pm.comp hm).aemeasurable, ← lintegral_const]
  exact lintegral_mono fun _ => lintegral_mono fun _ => pb _ _

variable [IsFiniteMeasure (autoMeasure n F)]

lemma strong_of_compact {S : Set G} (hs : IsCompact S)
    (hc : ∀ g : G, detNorm g = 1 → ∃ γ, rat γ * g ∈ S) :
    Strong n F := by
  intro p hp
  obtain ⟨A, hA⟩ := (hs.image continuous_log_height).bddAbove
  obtain ⟨B, hB, hb⟩ := split_bound (n := n) (F := F)
  let q := (p/2) / B
  have hq : 0 < q := by unfold q; positivity
  let b (t : T) := ee (q*(B+A) - p/2 * |t.toAdd|)
  refine ⟨_, q, hs.image continuous_finite, hq, (∫⁻ t, b t) * autoMeasure n F Set.univ,
    ENNReal.mul_ne_top (ee_integral (by positivity : 0 < p/2) _) (measure_ne_top _ _),
    fun f hf a h => ?_⟩
  have bm : Measurable b := by
    change Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (q*(B+A)-p/2*|t|)))
    fun_prop
  rw [mul_right_comm, ← lintegral_mul_const _ bm]
  refine dq_bound f hf (fun t g hg => ?_)
  obtain ⟨γ, hγ⟩ := hc g hg
  let x := split n F t * (rat γ * g)
  have hx : MGL.finite x ∈ MGL.finite '' S := by
    unfold x
    rw [map_mul, finite_split, one_mul]
    exact Set.mem_image_of_mem _ hγ
  refine ⟨γ, (h x hx).trans (mul_le_mul' (ee_mono ?_) le_rfl)⟩
  have he : logDet x = t := by
    unfold x
    rw [map_mul, map_mul, logDet_split, logDet_rat, logDet_eq_one.mpr hg, one_mul, mul_one]
  rw [he]
  calc
    _ ≤ q*(B*(|t.toAdd|+1)+A) - p*|t.toAdd| := by
      gcongr
      exact (log_height_mul ..).trans (add_le_add (hb t) (hA ⟨_, hγ, rfl⟩))
    _ = _ := by
      have eq : q * B = p/2 := div_mul_cancel₀ _ hB.ne'
      linear_combination |t.toAdd| * eq

public lemma strong_one : Strong 1 F := by
  have : IsFiniteMeasure (autoMeasure 1 F) := by
    constructor
    rw [← spaceMeasure_univ]
    exact isCompact_univ.measure_lt_top
  obtain ⟨_, hs, hc⟩ := compact_one F
  exact strong_of_compact hs hc

end OAI.NumberTheory.Langlands.ReductionPack
