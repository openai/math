module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerPolarizationMatrices
public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerAction
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs

import OAI.NumberTheory.Transcendence.IteratedPeriods.PuncturedLinePaths
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Polarization of the rank-two Kummer filtration

The logarithm on the punctured line translates the filtration. The central
monodromy weight filtration is given by the two integral weights, and the
Hermitian pairing polarizes the translated filtration in the upper half-plane.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.KummerPolarization

open Matrix MumfordTate MumfordTate.Spec Groups Filter Topology KummerPath KummerVariation
open scoped ComplexConjugate unitInterval

local notation "ι₂" => Fin 2

/-- The degree-zero step is the line of vectors `(a, z * a)`. -/
def filtration (z : ℂ) : Filtration ι₂ := hodgeF (hodgeAction z)

lemma filtration_antitone (z : ℂ) : Antitone (filtration z) := by
  intro _ _ le
  exact DirectSum.part_mono _ fun _ h => le.trans h

lemma filtration_eq_bot (z : ℂ) {p : ℤ} (hp : 0 < p) : filtration z p = ⊥ :=
  bot_unique ((filtration_antitone z (by omega : 1 ≤ p)).trans (isHodgeSplitting_hodgeAction z).F_one.le)

lemma filtration_eq_top (z : ℂ) {p : ℤ} (hp : p < 0) : filtration z p = ⊤ :=
  top_unique fun _ _ => ((isHodgeSplitting_hodgeAction z).mem_F ..).mpr fun i h => by omega

lemma mem_filtration_zero (z : ℂ) (v : ι₂ → ℂ) : v ∈ filtration z 0 ↔ v 1 = z * v 0 := by
  rw [filtration, (isHodgeSplitting_hodgeAction z).mem_F]
  simp [kummerShear, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two, neg_add_eq_zero]
  exact eq_comm

lemma translate_filtration (w z : ℂ) :
    push (kummerShear w).val (filtration z) = filtration (w + z) := by
  ext p v
  obtain ⟨u,rfl⟩ := (mulVec_surjective_iff_isUnit.mpr (kummerShear w).isUnit) v
  rw [push, ← mulVecLin_apply,
    ← Submodule.mem_comap, Submodule.comap_map_eq_of_injective
      (mulVec_injective_iff_isUnit.mpr (kummerShear w).isUnit),
    mulVecLin_apply, filtration, filtration, (isHodgeSplitting_hodgeAction z).mem_F,
    (isHodgeSplitting_hodgeAction _).mem_F,
    mulVec_mulVec, ← Units.val_mul, ← kummerShear_mul, _root_.mul_inv_rev, inv_mul_cancel_right]

lemma lowers_filtration (A : Mat ι₂) (z : ℂ) : Lowers A (filtration z) := by
  intro p v h
  by_cases hp : 0 < p
  · rw [filtration_eq_bot _ hp, Submodule.mem_bot] at h
    simp [h]
  · rw [filtration_eq_top _ (by omega)]
    exact Submodule.mem_top

lemma horizontal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ}
    {x : E} (h : AnalyticAt ℂ f x) :
    H.VHS.Horizontal (fun y => filtration (f y)) x where
  rank p := Eventually.of_forall fun y => by
    rw [← sub_add_cancel (f y) (f x), ← translate_filtration]
    exact Submodule.finrank_map_le ..
  lift p v hv := by
    refine ⟨fun y => (kummerShear (f y - f x)).val *ᵥ v, ⟨?_, Eventually.of_forall fun y => ?_⟩,
      by simp [kummerShear_zero], fun a => ?_⟩
    · apply AnalyticAt.pi
      intro i
      fin_cases i <;>
        simp [kummerShear, mulVec, dotProduct, Fin.sum_univ_two] <;> fun_prop
    · have e := translate_filtration (f y - f x) (f x)
      rw [sub_add_cancel] at e
      rw [← e]
      exact ⟨v,hv,rfl⟩
    · by_cases hp : 0 < p
      · rw [filtration_eq_bot _ hp, Submodule.mem_bot] at hv
        simp [hv]
      · rw [filtration_eq_top _ (by omega)]
        exact Submodule.mem_top

lemma analyticAt_logarithmicShift (k : ℤ) {t : ℂ} (p : Path (0 : ℂ) t)
    (hp : AvoidsPole p.toContinuousMap) :
    AnalyticAt ℂ (fun z => logarithmicShift k (p.trans (.segment t z)).toContinuousMap) t := by
  have ht : 1 + t ≠ 0 := by simpa using hp 1
  let q := p.trans (.refl t)
  have hq : AvoidsPole q.toContinuousMap := hp.trans (fun _ => ht)
  have l := ((PathLimit.const p).trans
    (PathLimit.segment tendsto_const_nhds (tendsto_id (x := 𝓝 t)))).mapLimit
  rw [Path.segment_same] at l
  have e : AnalyticAt ℂ (fun z => logDisplacement q.toContinuousMap +
      Complex.log ((1+z)/(1+t))) t := by
    refine analyticAt_const.add (AnalyticAt.clog ?_ ?_)
    · fun_prop
    · simp [ht]
  apply analyticAt_const.mul
  apply AnalyticAt.div_const
  apply e.congr
  filter_upwards [l.eventually hq.eventually_logDisplacement] with z dz
  simpa using dz.2.symm

lemma logarithmicShift_im (k : ℤ) {p : C(I,ℂ)} (hp0 : p 0 = 0) (hp : AvoidsPole p) :
    (logarithmicShift k p).im = k * Real.log ‖1+p 1‖ / (2 * Real.pi) := by
  obtain ⟨l,_,h,d⟩ := hp.exists_logLift
  have ex : Complex.exp (logDisplacement p) = 1 + p 1 := by
    rw [d, Complex.exp_sub, h, h, hp0, add_zero, div_one]
  rw [← ex, Complex.norm_exp, Real.log_exp]
  rw [logarithmicShift, tatePeriod, div_mul_eq_div_div, Complex.div_I, show 2 * (Real.pi : ℂ) =
    Complex.ofReal (2 * Real.pi) by simp]
  generalize 2 * Real.pi = r
  simp [mul_div_assoc]

theorem mem_monodromyWeight (a : ℤ) (v : ι₂ → ℂ) :
    v ∈ mw translationGenerator (a + 1) ↔ ∀ i, a < -(weight i : ℤ) → v i = 0 := by
  constructor
  · rw [← (isWeightAdapted_hodgeAction 0).mem_W]
    suffices mw translationGenerator (a+1) ≤ hodgeW (hodgeAction 0) a from fun h => this h
    refine mw_le.mpr fun j k h x hx => ?_
    match j with
    | 0 =>
      rw [pow_zero, one_mulVec] at hx ⊢
      rw [(isWeightAdapted_hodgeAction 0).mem_W]
      intro i hi
      fin_cases i <;> norm_num [weight] at hi
      · obtain rfl : k = 0 := by omega
        rw [zero_add, pow_one, translationGenerator_mulVec] at hx
        exact congrFun hx 1
      · omega
    | 1 =>
      rw [pow_one, translationGenerator_mulVec, (isWeightAdapted_hodgeAction 0).mem_W]
      intro i hi
      fin_cases i
      · rfl
      · norm_num [weight] at hi; omega
    | j+2 =>
      rw [pow_add, translationGenerator_sq, Matrix.mul_zero, zero_mulVec]
      exact Submodule.zero_mem _
  · intro h
    by_cases b : 0 ≤ a
    · rw [← one_mulVec v, ← pow_zero translationGenerator]
      apply mem_mw (k := 1) (by omega)
      rw [show 1+1 = 2 from rfl, translationGenerator_sq, zero_mulVec]
    have v0 : v 0 = 0 := h _ (by simp [weight]; omega)
    by_cases c : -2 ≤ a
    · rw [show v = translationGenerator^1 *ᵥ ![v 1, 0] from by
        rw [pow_one, translationGenerator_mulVec]; funext i; fin_cases i <;> simp [v0]]
      apply mem_mw (k := 0) (by omega)
      rw [mulVec_mulVec, ← pow_add, show 0+1+1 = 2 from rfl, translationGenerator_sq, zero_mulVec]
    have vz : v = 0 := funext (fun i => h i (by unfold weight; omega))
    rw [vz]; exact Submodule.zero_mem _

lemma star_mem_filtration_iff (z : ℂ) (p : ℤ) (v : ι₂ → ℂ) :
    star v ∈ filtration z (-p) ↔ ∀ u ∈ filtration z p, pairing.h u v = 0 := by
  rcases lt_trichotomy p 0 with l|e|g
  · rw [filtration_eq_top _ l, filtration_eq_bot _ (by omega), Submodule.mem_bot, star_eq_zero]
    exact ⟨by rintro rfl u _; exact map_zero _,
      fun h => pairing.model.nondeg _ (fun u => h _ Submodule.mem_top)⟩
  · rw [e, neg_zero, mem_filtration_zero]
    change conj (v 1) = z * conj (v 0) ↔ _
    rw [← (starRingEnd ℂ).injective.eq_iff]
    simp only [map_mul, starRingEnd_self_apply]
    constructor
    · intro h u hu
      rw [pairing_apply, (mem_filtration_zero _ _).mp hu, map_mul, h]
      ring
    · intro h
      have c := h ![1,z] (by simp [mem_filtration_zero])
      rw [pairing_apply] at c
      symm
      simpa [sub_eq_zero] using c
  · rw [filtration_eq_bot _ g, filtration_eq_top _ (by omega)]
    simp

lemma pairing_self_re_of_mem_filtration_zero (z : ℂ) (v : ι₂ → ℂ) (hv : v 1 = z * v 0) :
    (pairing.h v v).re = 2 * Complex.normSq (v 0) * z.im := by
  rw [pairing_apply, hv]
  simp [Complex.normSq_apply]
  ring

lemma normSq_first_pos_of_mem_filtration_zero (z : ℂ) (v : ι₂ → ℂ) (hv : v 1 = z * v 0) (hne : v ≠ 0) :
    0 < Complex.normSq (v 0) := by
  rw [Complex.normSq_pos]
  intro e
  apply hne; funext i; fin_cases i <;> simp [hv, e]

/-- The Kummer pairing polarizes the translated filtration in the upper half-plane. -/
theorem positive (z : ℂ) (hz : 0 < z.im) : pairing.Positive (filtration z) where
  anti := filtration_antitone z
  top := filtration_eq_top _ (by decide)
  bot := filtration_eq_bot _ (by decide)
  pos p v hv hne orth := by
    change 0 < (-1 : ℝ)^p * (pairing.h v v).re
    have h := (star_mem_filtration_iff z (p+1) v).mpr orth
    have l : p ≤ 0 := by
      by_contra! hp
      rw [filtration_eq_bot _ hp, Submodule.mem_bot] at hv
      contradiction
    have g : -1 ≤ p := by
      by_contra! hp
      rw [filtration_eq_bot _ (by omega), Submodule.mem_bot, star_eq_zero] at h
      contradiction
    interval_cases p
    · have e : v 1 = conj z * v 0 := by
        simpa using congrArg (starRingEnd ℂ) ((mem_filtration_zero ..).mp h)
      have := normSq_first_pos_of_mem_filtration_zero _ _ e hne
      rw [pairing_self_re_of_mem_filtration_zero _ _ e]
      simp
      positivity
    · rw [mem_filtration_zero] at hv
      have := normSq_first_pos_of_mem_filtration_zero _ _ hv hne
      rw [pairing_self_re_of_mem_filtration_zero _ _ hv, zpow_zero, one_mul]
      positivity

end OAI.NumberTheory.Transcendence.IteratedPeriods.KummerPolarization
