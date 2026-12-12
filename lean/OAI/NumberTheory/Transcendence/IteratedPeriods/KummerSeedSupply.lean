module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerSeed
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLiftOperations
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLiftTensorProof
import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerVariation

import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerPolarization
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The rank-two Kummer variation is obtained as a quotient of a tensor product of polarized nilpotent orbits. -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods.KummerVariation

open Matrix MumfordTate.Spec Groups Filter Topology KummerPath KummerPolarization
open scoped unitInterval Kronecker Matrix.Norms.Elementwise

local notation "D" => Fin 2
local notation "iC" => Int.castRingHom ℂ

variable {ι : Type} (x : ι → ℂ)

lemma map_mon (k : ℤ) (y) (p) :
    ((variation x k).mon y p).val.map iC = (kummerShear ((k * winding p : ℤ) : ℂ)).val :=
  congrArg Units.val (map_kummerShear iC (k * winding p))

lemma antipodal_nilpotentOrbit {k : ℤ} (hk : k = 0 ∨ k = 1) (y) (p : C(I,ℂ))
    (hp : (family x).IsBasedPath y p) {r Y : ℝ} (hr : 0 ≤ r)
    (sh : (family x).shallow y r (p 1)) (hY : 1 * (r+1) ≤ Y) :
    Antipodal pairing (-1) (push (nilpotentOrbitMatrix translationGenerator Y) (filtration (logarithmicShift k p))) := by
  rw [nilpotentOrbitMatrix, exp_translationGenerator, translate_filtration]
  rw [isBasedPath_iff] at hp
  refine ⟨positive _ ?_, fun i v => by rw [show -1 - i + 1 = -i by omega, star_mem_filtration_iff]⟩
  have lo : -r ≤ Real.log ‖1+p 1‖ := by
    rw [← Real.exp_le_exp, Real.exp_log (norm_pos_iff.mpr (hp.2 _))]
    simpa [family, add_comm] using sh.2 (0 : Fin 1)
  rw [Complex.add_im, logarithmicShift_im _ hp.1 hp.2]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    zero_mul, one_mul, zero_add]
  suffices -r ≤ (k : ℝ) * Real.log ‖1+p 1‖ / (2 * Real.pi) by linarith
  rw [le_div_iff₀ (by positivity)]
  rcases hk with rfl|rfl
  · simp; positivity
  · rw [Int.cast_one, one_mul]
    refine le_trans ?_ lo
    nlinarith only [hr, Real.two_le_pi]

def polarizedNilpotentLift [Fintype ι] (k : ℤ) (hk : k = 0 ∨ k = 1) : PolarizedNilpotentLift (variation x k) where
  d := 1
  pos := by decide
  N := translationGenerator
  Q := pairing
  iso y p _ := by rw [map_mon]; exact pairing_isom _
  comm y p _ := by rw [map_mon]; exact commute_translationGenerator _
  nil := ⟨2,translationGenerator_sq⟩
  skew := pairing_skew
  lowers _ _ _ := lowers_filtration _ _
  mw j v := by
    rw [← sub_add_cancel j 1, mem_monodromyWeight]
    change _ ↔ ∀ i, j - 1 + 1 < _ - (weight i : ℤ) → _
    exact forall_congr' fun i => imp_congr (by omega) Iff.rfl
  horiz y t p hp :=
    have a := (analyticAt_logarithmicShift k p ((valid_iff ..).mp hp)).comp
      (f := Prod.snd) (x := (y,t)) analyticAt_snd
    horizontal a
  polarized :=
    ⟨1,Eventually.of_forall fun y p hp _ hr sh _ hY => antipodal_nilpotentOrbit x hk y p hp hr sh hY⟩

lemma tensorProjection_isMap :
    ((variation x 0).tensor (variation x 1)).Map (variation x 1) (tensorProjection ℚ) := by
  constructor
  · intro y p _
    have h : tensorProjection ℤ * (((variation x 0).tensor (variation x 1)).mon y p).val =
        ((variation x 1).mon y p).val * tensorProjection ℤ := by
      simp only [PuncturedLineVariation.tensor, variation, glTens_val, kummerShear_val, zero_mul]
      exact tensorProjection_mul_action ..
    rw [map_tensorProjection, ← map_tensorProjection iC, ← Matrix.map_mul, ← Matrix.map_mul, h]
  · intro y p _ z
    have e : logarithmicShift 0 p = 0 := by simp [logarithmicShift]
    simp only [map_tensorProjection, PuncturedLineVariation.tensor, variation, glTens_val, e, hodgeAction_val, mul_zero, sub_zero]
    exact tensorProjection_mul_action ..

theorem hasPolarizedLift [Fintype ι] [PolarizedLiftTensorTheory] : (variation x 1).HasPolarizedLift := by
  obtain ⟨f,h⟩ := PolarizedLiftTensorTheory.tensor (polarizedNilpotentLift x 0 (.inl rfl)) (polarizedNilpotentLift x 1 (.inr rfl))
  refine f.quotient (tensorProjection ℚ) (tensorProjection_isMap x) tensorProjection_surjective ?_
  rw [map_tensorProjection, h]
  exact tensorProjection_mul_generator

def chart : FilteredFrameFamily ℂ D where
  degree := Fin.val
  basis z := kummerShear (-tatePeriod⁻¹ * Complex.log (1+z))

lemma transverse_chart : chart.Transverse 0 where
  analytic := by
    change AnalyticAt ℂ (fun z i j => !![1,0; -tatePeriod⁻¹ * Complex.log (1+z),1] i j) 0
    refine AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
    fin_cases i <;> fin_cases j <;> try exact analyticAt_const
    exact analyticAt_const.mul (AnalyticAt.clog (by fun_prop) (by simp))
  shift := Eventually.of_forall fun _ _ _ _ h => by dsimp [chart] at h; omega

def seed [Fintype ι] [PolarizedLiftTensorTheory] : KummerSeed x where
  base := family x
  variation := arithmeticVariation x
  hasLift := hasPolarizedLift x
  cyclicOrder_eq_zero := rfl
  cyclicVector_eq := rfl
  weight_eq := rfl
  hodgeAction _ t := by
    change (hodgeAction (logarithmicShift 1 0) t).val = _
    rw [logarithmicShift_zero, hodgeAction_zero, tateScaling_eq_diagonal, tateCharacter_val]
  galoisAction _ _ := tateScaling_eq_diagonal _
  aux_eq := rfl
  logScale := -tatePeriod⁻¹
  logScale_ne_zero := neg_ne_zero.mpr (inv_ne_zero tatePeriod_ne_zero)
  chart := chart
  degree_eq := rfl
  matrix _ := rfl
  transverse := transverse_chart
  realizes := by
    filter_upwards [eventually_logarithmicShift_segment] with z hz y
    change FrameRealizesFiltration _ (hodgeF (hodgeAction (logarithmicShift 1 _)))
    rw [hz]
    exact (isHodgeSplitting_hodgeAction _).realizes

public theorem of_polarized_tensor_lifts [PolarizedLiftTensorTheory] : KummerSeedSupply where
  exists_seed x := ⟨seed x⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.KummerVariation

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

/-- The Kummer seeds exist for every finite family of transverse parameters. -/
public theorem KummerSeedSupply.holds : KummerSeedSupply :=
  @KummerVariation.of_polarized_tensor_lifts PolarizedLiftTensorTheory.holds

end OAI.NumberTheory.Transcendence.IteratedPeriods
