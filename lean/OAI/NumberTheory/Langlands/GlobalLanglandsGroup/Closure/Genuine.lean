module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Tower
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalBijection
public import OAI.NumberTheory.Langlands.Genuine
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.StExists.StAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WeakRec.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Inverse
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Forward
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.StClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Ramanujan

/-! Inverse and local group identifications. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

open HeckeLFunctions

attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam
attribute [local instance] weak twist

variable {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]

theorem corr : Corr T.K := by
  exact InverseMain.corr (inverseRank T)

attribute [local instance] corr

/-- P6 inv:main. -/
theorem bijection {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    (n : ℕ) [NeZero n] : GlobalBijection T.K ι n := by
  exact (Corr.upTo ι).bijection le_top

theorem st : StExists := by
  apply _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.st
  intro n _ _
  exact ramanujan ℚ n le_top

theorem genuine : GenuineLocal T.K := by
  have := EnoughSpectra.proved
  exact genuineLocal T.K st

attribute [local instance] genuine

theorem weakRec : WeakRec T.K := by
  have := EnoughSpectra.proved
  exact _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.weakRec T.K

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
