module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Tower
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Result
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SimultaneousSatakeEquations
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.NumberTheory.Langlands.Satake.LawClosure
import OAI.NumberTheory.Langlands.RS.ClosureFinitePoles
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Assemble

/-! Forward result. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

open HeckeLFunctions RepresentationTheory.Langlands

attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam

/-- P6 `ex:main` (the field `main`), packaged with rank-scoped WeakCorr and TwistCorr
(all ranks). -/
theorem forward {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : Forward.Result T.K := by
  have := EnoughSpectra.proved
  have := _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.spine
  have := hasFlath
  have := Satake.law
  exact Forward.result T.K EnoughSpectra.analytic RS.haveFiniteUpper

theorem weak {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : WeakCorr T.K := by
  exact (forward T).weakCorr

theorem twist {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : TwistCorr T.K := by
  exact (forward T).twistCorr

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
