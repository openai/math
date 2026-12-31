module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Result
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.AllStraight
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.ResultProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.TransferProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.AbTimeProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WeilProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.CompletedFunctions
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure
import OAI.NumberTheory.Langlands.ParamFamilyClosure
import OAI.NumberTheory.Langlands.LocalWeil.WeilClosure
import OAI.NumberTheory.Langlands.ArtinClosure
import OAI.NumberTheory.Langlands.GlobalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Result

/-! P6 functoriality results. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open FundamentalCurve

attribute [local instance] spine

variable {B : Langlands.Base} [B.Valid] (T : Tower B) [T.Valid]

/-- P6 coefficient compatibility. -/
theorem transferTower : TransferCoeff T.K :=
  transferCoeff T.K

/-- P6 fun:straight. -/
theorem timeTower : AbTime T.K ∧ AllStraight T :=
  ⟨abTime T.K, allStraight T (abTime T.K)⟩

/-- P6 functoriality and applications not referencing a curve. -/
theorem result : Result := by
  obtain ⟨B,_,T,_⟩ := Closure.existsTower
  have := Satake.classify
  have := artinTheory
  have := ParamFamily.inductionTheoryClosed
  have := LocalWeil.indFiniteAPI
  have := weilLocalization
  have := HaveComponent.proved
  exact assemble T.K (locWeil T.K) (fun ι => Closure.ze T ι)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
