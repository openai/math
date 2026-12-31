module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Analytic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Standard
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RankOne
import OAI.NumberTheory.Langlands.Param.FamilyOps
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Genuine
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec.FormalClosure
import OAI.NumberTheory.Langlands.FiniteRS.PairClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.ParamFamilyClosure

/-!
# Hasse standard comparison assembly
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Standard

open GlobalLanglandsGroup FiniteRS BZ

variable {F : Type} [Field F] [NumberField F]

attribute [local instance]
  spine ScRec.formal pairTheory classification localReciprocity ParamFamily.eulerTheory

/-- Per-place pair conductor via LLC epsilon matching. -/
theorem local_conductor (v : FinPlace F) (π τ : Irr v.Comp) :
    (localRec π * localRec τ).artin = (pairConductor π τ : ℝ) := by
  obtain ⟨_, _, T, _⟩ := Closure.existsTower
  let := Closure.weakRec T
  exact artin v (globalization F) T.K π τ

theorem standard (A : Isobar F) :
    A.standardData = A.params.euler := by
  obtain ⟨_, _, T, _⟩ := Closure.existsTower
  let e : ClosureHom ℚ F := .of (algebraMap ℚ F)
  refine isobar local_conductor ?_ ?_ A
  · intro I
    rw [ParamCorr.params T.K e]
    exact LocSM1.unram _
  · rw [ParamCorr.cusp T.K e, coeff_trivial,
      URep.Class.toParam_one, Param.locFamily_one]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Standard
