module

public import Mathlib.Analysis.Complex.Circle
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.SectorAPI
public import OAI.NumberTheory.Langlands.PicLie
public import OAI.NumberTheory.Langlands.HeckePNT
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw.WeylHorizon
import OAI.NumberTheory.Langlands.PNT.Higher
import OAI.NumberTheory.Langlands.PNT.Rational
import OAI.NumberTheory.Langlands.PNT.Operations
import OAI.NumberTheory.Langlands.FinPlace.FrobOrder
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.ProductFormula

/-!
# Split Picard angular sample
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open MeasureTheory.Langlands Langlands
open Langlands.ArithmeticIntersections Langlands.PNT _root_.MeasureTheory _root_.Filter

variable (B : Base) (F : GField)

def branch : Sample B.P (PicZero F) where
  sel p := {e | p ∈ (B.artin F).retained ∧ (B.artin F).h p e = 1}
  h p e := PicZero.prime (B.sector p e F)

variable (χ : PicZero F →ₜ* Circle)

-- Reprise the character step in PNT.Net.PicardProof.
open Classical in
private lemma prime_pnt [HeckePNT] :
    HasPNT (ideals F) (fun v => (χ (PicZero.prime v) : ℂ))
      (if χ = 1 then 1 else 0) := by
  let inc : Circle →ₜ* ℂˣ := ⟨Circle.toUnits,
    Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val⟩
  let ψ : HeckeChar F := inc.comp (χ.comp (PicZero.mk F))
  have hu : ψ.IsUnitary := fun x => Circle.norm_coe _
  have hp (h : ψ.IsNormPow) : ψ = 1 := by
    obtain ⟨z, h⟩ := h
    refine ContinuousMonoidHom.ext fun x => ?_
    let t := IdeleClass.modulus F x
    have e : ψ x = ψ (IdeleClass.split F t) := by
      apply Units.ext
      rw [h, HeckeChar.coe_normPow, HeckeChar.coe_normPow, IdeleClass.modulus_split]
    change ψ x = 1
    rw [e]
    change inc (χ (PicZero.mk F _)) = _
    rw [PicZero.mk_split, map_one, map_one]
  have trivial_iff : χ = 1 ↔ ψ = 1 := by
    constructor
    · intro h
      refine ContinuousMonoidHom.ext fun x => ?_
      change inc (χ _) = 1
      rw [h]
      exact map_one inc
    · intro h
      refine ContinuousMonoidHom.ext fun y => ?_
      obtain ⟨x, rfl⟩ := PicZero.mk_surjective F y
      apply Subtype.ext
      change (ψ x : ℂ) = 1
      rw [h]; rfl
  have val : (fun v => (χ (PicZero.prime v) : ℂ)) = ψ.atPrime := by
    funext v
    have unram : (ψ.localComponent v.toPlace).Unramified := by
      intro x hx
      have hz : ordInt x.val = 0 := by
        rw [← WithTop.coe_eq_coe, coe_ordInt x.ne_zero]
        exact ord_eq_zero.mpr hx
      change inc (χ (PicZero.mk F (IdeleClass.single v.toPlace x))) = 1
      rw [PicZero.mk_single_finite, hz, zpow_zero, map_one, map_one]
    rw [HeckeChar.atPrime, unram.roots_eq, Multiset.sum_singleton]
    rfl
  simpa only [val, trivial_iff] using HeckePNT.character ψ hu hp

open Classical in
private lemma haar :
    ∫ x, (χ x : ℂ) ∂haarProb (PicZero F) = if χ = 1 then 1 else 0 := by
  let I := ∫ x, (χ x : ℂ) ∂haarProb (PicZero F)
  split
  · next h => simp [h]
  · next h =>
    by_contra nz
    refine h (ContinuousMonoidHom.ext fun g => Subtype.ext ?_)
    have e : (χ g : ℂ) * I = 1 * I := by
      unfold I
      rw [one_mul, ← integral_const_mul]
      simp_rw [← Circle.coe_mul, ← map_mul]
      exact integral_mul_left_eq_self (fun x => (χ x : ℂ)) g
    exact mul_right_cancel₀ nz e

private def wt (v : FinPlace F) : ℂ :=
  if v.q = v.p.val then χ (PicZero.prime v) else 0

private lemma packaged [HeckePNT] :
    HasPNT primes (fun p => ∑ v ∈ FinPlace.placesOver F p, wt F χ v)
      (∫ x, (χ x : ℂ) ∂haarProb (PicZero F)) := by
  classical
  have h : HasPNT (ideals F) (wt F χ) (∫ x, (χ x : ℂ) ∂haarProb (PicZero F)) := by
    rw [haar]
    exact (prime_pnt F χ).degree_one (D := 1) (by simp)
  apply (grouping_primes _).law.mp
  have e : (overPrimes F).theta (wt F χ) = (ideals F).theta (wt F χ) := by
    funext X
    let D (v : FinPlace F) := v.q = v.p.val
    have cut (S : Size (FinPlace F)) :
        S.theta (wt F χ) X = ∑ v ∈ (S.through X).filter D, S.L v • wt F χ v :=
      (Finset.sum_subset (Finset.filter_subset ..) fun v hv hnot => by
        simp [wt, show ¬ D v from fun d => hnot (Finset.mem_filter.mpr ⟨hv, d⟩), D]).symm
    rw [cut, cut]
    refine Finset.sum_congr ?_ ?_
    · ext v
      by_cases h : v.q = v.p.val <;> simp [D, h]
    · intro v hv
      simp [show v.q = v.p.val from (Finset.mem_filter.mp hv).2]
  unfold HasPrimeLaw
  rw [e]
  exact h

/-- Degree one on the unramified slice. -/
lemma frob_iff {v : FinPlace F} (hp : v.p ∈ (B.artin F).retained) :
    (v.arFrob ℚ = 1 ↔ v.q = v.p.val) ∧
    (v.q = v.p.val → v.decomp ℚ = ⊥) := by
  have ram : v.ramIdx ℚ = 1 := (notMem_ramPrimes ..).mp hp _ rfl
  have deg : v.q = v.p.val ↔ v.inertiaDeg ℚ = 1 := by
    rw [← FinPlace.q_pow_inertiaDeg (K := ℚ) (w := v) rfl, FinPlace.q_rat,
      FinPlace.p_restrict]
    rw [← (pow_right_strictMono₀ v.p.property.one_lt).injective.eq_iff (a := v.inertiaDeg ℚ) (b := 1), pow_one]
  have bot (l : v.inertiaDeg ℚ = 1) : v.decomp ℚ = ⊥ :=
    Subgroup.card_eq_one.mp (by rw [v.card_decomp ℚ, ram, l, one_mul])
  rw [deg]
  refine ⟨⟨fun h => ?_, fun l => ?_⟩, bot⟩
  · have d := (v.arFrob_zpow_mem ℚ 1).mp (by rw [h]; simp)
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast d)
  · simpa [bot l] using v.arFrob_mem ℚ

lemma split_weight {v : FinPlace F} (hp : v.p ∈ (B.artin F).retained)
    (h : v.q = v.p.val) :
    v.toPlace.weight = (Module.finrank ℚ F : ℝ)⁻¹ := by
  have bot := (frob_iff B F hp).2 h
  let f (g : Gal(F/ℚ)) : FinPlace.placesOver F v.p := ⟨g • v, by
    simpa [FinPlace.p_restrict] using congrArg FinPlace.p (FinPlace.restrict_smul (w := v) (σ := g))⟩
  have inj : Function.Injective f := by
    intro g k e
    have he : (k⁻¹ * g) • v = v := by
      rw [mul_smul, inv_smul_eq_iff]
      exact congrArg Subtype.val e
    have m : k⁻¹ * g ∈ v.decomp ℚ := congrArg FinPlace.toPlace he
    rw [bot] at m
    exact (inv_mul_eq_one.mp m).symm
  have card : (FinPlace.placesOver F v.p).card = Module.finrank ℚ F :=
    (FinPlace.card_placesOver_le ..).antisymm (by
      have h := Nat.card_le_card_of_injective f inj
      rwa [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_coe] at h)
  rw [v.weight_eq_inv_card, card]

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

lemma branch_meas : (branch B F).IsMeasurable where
  measurable_h p := ((B.isLocallyConstant_sector p F).comp PicZero.prime).continuous.measurable
  measurable_sel p := by
    let s := {v : FinPlace F | p ∈ (B.artin F).retained ∧ v.arFrob ℚ = 1}
    exact ((B.isLocallyConstant_sector p F) s).measurableSet

private lemma moment (p : Nat.Primes) (hp : p ∈ (B.artin F).retained) :
    ∫ x, (χ x : ℂ) ∂(branch B F).law (Module.finrank ℚ F) p =
      ∑ v ∈ FinPlace.placesOver F p, wt F χ v := by
  classical
  let s := branch B F
  let pick : PEval B.P p → FinPlace F := fun e => B.sector p e F
  let w (v : FinPlace F) :=
    ({e | pick e = v} : Set (PEval B.P p)).indicator (fun _ => wt F χ v)
  have ms v : MeasurableSet {e | pick e = v} :=
    ((B.isLocallyConstant_sector p F) {v}).measurableSet
  have eq e :
      (s.sel p).indicator (fun e => (χ (s.h p e) : ℂ)) e =
      ∑ v ∈ FinPlace.placesOver F p, w v e := by
    let v := pick e
    have vp : v.p = p := B.p_sector ..
    rw [Finset.sum_eq_single_of_mem v ((v.mem_placesOver p).mpr vp)]
    · have he : e ∈ s.sel p ↔ v.q = v.p.val :=
        (and_iff_right hp).trans (frob_iff B F (vp.symm ▸ hp)).1
      rw [Set.indicator, show w v e = wt F χ v from Set.indicator_of_mem rfl _,
        wt]
      by_cases q : v.q = v.p.val
      · rw [ite_eq_left (he.mpr q), ite_eq_left q]
        rfl
      · rw [ite_eq_right (he.not.mpr q), ite_eq_right q]
    · exact fun _ _ ne => Set.indicator_of_notMem (Ne.symm ne) _
  have d : 0 < (Module.finrank ℚ F : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  have c : Continuous (fun x => (χ x : ℂ)) :=
    continuous_subtype_val.comp χ.continuous
  rw [(branch_meas B F).law_eq_smul_map, integral_smul_measure, ENNReal.toReal_ofReal d.le,
    integral_map ((branch_meas B F).measurable_h p).aemeasurable c.aestronglyMeasurable,
    ← integral_indicator ((branch_meas B F).measurable_sel p), funext eq,
    integral_finsetSum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun v hv => ?_
    have vp := (v.mem_placesOver p).mp hv
    have mass : (pLaw B.P p).real {e | pick e = v} = v.toPlace.weight :=
      B.prob_sector p v vp
    unfold w
    rw [integral_indicator (ms v), setIntegral_const, mass]
    by_cases q : v.q = v.p.val
    · rw [split_weight B F (vp.symm ▸ hp) q, smul_smul, mul_inv_cancel₀ d.ne', one_smul]
    · simp [wt, q]
  · exact fun v _ => (integrable_const _).indicator (ms v)

lemma branch_horizon [HeckePNT]
    (sep : ∀ x y : PicZero F, x ≠ y → ∃ ψ : PicZero F →ₜ* Circle, ψ x ≠ ψ y)
    (co : (B.artin F).retained ∈ cofinite) :
    (branch B F).IsHorizon (Module.finrank ℚ F) where
  toIsMeasurable := branch_meas B F
  pos := Nat.cast_pos.mpr Module.finrank_pos
  horizon := by
    have (p : Nat.Primes) : IsFiniteMeasure ((branch B F).law (Module.finrank ℚ F) p) :=
      ⟨by
        rw [Sample.law, Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    apply HorizonLaw.of_character _ sep
    intro ψ
    apply (packaged F ψ).congr_cofinite
    exact eventually_of_mem co fun p hp => moment B F ψ p hp

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
