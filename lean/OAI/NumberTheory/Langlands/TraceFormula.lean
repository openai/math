module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CharacterLaw.Character
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.CylExtend
import OAI.NumberTheory.Langlands.ArchReal
import OAI.NumberTheory.Langlands.LFuncPrimes

/-!
# Expanding the Euler trace expression
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter _root_.MeasureTheory
open scoped ContDiff ComplexConjugate

lemma conj_archDist (μ : ℂ) (f : ℝ → ℂ) :
    conj (archDist μ f) = archDist (conj μ) (fun x => conj (f x)) := by
  simp [archDist, ← integral_conj, archIntegrand, ← digammaℝ_conj, ← Complex.exp_conj, map_ofNat]

namespace EulerData
variable {K : Type} [Field K] [NumberField K] (D : EulerData K) {h : ℝ → ℂ}

lemma finite_support_primeTerm (hc : HasCompactSupport h) :
    (Function.support (D.primeTerm h)).Finite := by
  have hzero : ∀ᶠ p in cofinite, D.primeTerm h p = 0 := by
    obtain ⟨a, ha⟩ := hc.isCompact.bddAbove
    filter_upwards [(tendsto_primeTimeK K).eventually (eventually_gt_atTop a)] with p hp
    rw [primeTerm, image_eq_zero_of_notMem_tsupport (fun h => hp.not_ge (ha h)), mul_zero]
  exact hzero

end EulerData

namespace FundamentalCurve
open TimeGroup
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (E : URep.Class (ZF K ι)) {h : ℝ → ℂ}

lemma cylTest_character (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    CylTest (extend (KF K ι) (fun z => h z.1.toAdd * E.dual.char z)) :=
  ((cylTest_of_time hd hc).mul_right E.dual.urep.cylSmooth_char).extend

end FundamentalCurve

end OAI.NumberTheory.Langlands
