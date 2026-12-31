module

public import OAI.NumberTheory.Langlands.BlochKato.CentralLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra
import OAI.NumberTheory.Langlands.BlochKato.CentralLawProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Final.PureClosure

/-! Loc normalization: spectral Euler order matches geometric Euler order. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open GaloisReciprocity

variable [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine] [PeriodRings] [LocalWDData] [Backbone] [ReciprocitySpine]
    [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid]

theorem centralLaw : _root_.OAI.NumberTheory.Langlands.BlochKato.CentralLaw T.K := by
  let : PureBridge T.K := Final.pureBridge T
  let : PureAnalytic := Final.pureAnalytic T
  apply _root_.OAI.NumberTheory.Langlands.BlochKato.centralLaw
  intros
  exact PureBridge.aut_eq _ (by assumption) (by assumption)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
