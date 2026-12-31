module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.InverseMain.InverseMain
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalBijection
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Purity
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.MainClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PoleClosure

/-! Through-rank inverse correspondence. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

open HeckeLFunctions

attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam

variable {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] [HasCoeff T.K]

/-- P6 inv:main, through-rank, in coefficient conventions. -/
theorem inverseRank : InverseMain T.K := by
  have := EnoughSpectra.proved
  intro F _ _ ι
  exact inverseMain T.K EnoughSpectra.analytic (puRank T) boundedPole ι

/-- P6 inv:main, through-rank. -/
theorem bijectionRank {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    (N : ℕ∞) (hw : WeakCorrTo T.K ι N) (ht : TwistTo T.K ι N)
    (n : ℕ) [NeZero n] (hn : n ≤ N) :
    GlobalBijection T.K ι n := by
  exact (inverseRank T ι N hw ht).bijection hn

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
