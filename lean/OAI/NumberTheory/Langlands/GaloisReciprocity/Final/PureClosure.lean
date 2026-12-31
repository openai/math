module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.Parameter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.PureBridge.Bridge
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.RankinSelberg
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.CompletedFunctions
import OAI.NumberTheory.Langlands.GaloisReciprocity.Standard.StandardClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Spectral
import OAI.NumberTheory.Langlands.GaloisReciprocity.PureProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Dictionary

/-!
# P8 pure laws on spines
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Final

open GlobalLanglandsGroup

variable {B : Base} [B.Valid]

theorem parameterRH [LocSpine] [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra]
    (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : ParameterRH T.K := by
  let := spine
  exact _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.parameterRH Closure.rankin_product (Closure.ze T) Standard.standard

variable [LocSpine] [PeriodRings] [LocalWDData] [ReciprocitySpine]
attribute [local instance] finiteTransfer

theorem pureBridge (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : PureBridge T.K := by
  exact _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.pureBridge T.K

theorem pureAnalytic [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra] [Backbone] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] :
    PureAnalytic := by
  let := parameterRH T
  exact _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.pureAnalytic T.K

end OAI.NumberTheory.Langlands.GaloisReciprocity.Final
