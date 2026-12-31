module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.WeightMonodromy.Spine
public import OAI.NumberTheory.Langlands.BlochKato.Producers
public import OAI.NumberTheory.Langlands.BlochKato.ChannelProducer
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CentralLawClosure
import OAI.NumberTheory.Langlands.Reel.SWProduction
import OAI.NumberTheory.Langlands.Reel.SRProduction
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AcquireClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ReelClosure
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Result

/-! Movies on the P8 spine. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions

variable [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine] [PeriodRings] [LocalWDData] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.Spine]
    [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone] [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.ReciprocitySpine]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid]

theorem sw_producer : _root_.OAI.NumberTheory.Langlands.BlochKato.SWProducer T.K := by
  let := HaveComponent.proved
  let := T.acquire
  apply Reel.swProducer T.stock
  exact fun e X h => h.galInd e

theorem sr_producer : _root_.OAI.NumberTheory.Langlands.BlochKato.SRProducer T.K := by
  let := EnoughSpectra.proved
  let := T.acquire
  let := T.centralLaw
  let := T.rollInput
  apply Reel.sr_production T.stock
  exact fun e X h => h.galInd e

theorem channel_producer : _root_.OAI.NumberTheory.Langlands.BlochKato.ChannelProducer T.K := by
  let := EnoughSpectra.proved
  let := T.acquire
  let := T.centralLaw
  let := T.rollInput
  apply Reel.channel_production T.stock
  exact fun e X h => h.galInd e

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
