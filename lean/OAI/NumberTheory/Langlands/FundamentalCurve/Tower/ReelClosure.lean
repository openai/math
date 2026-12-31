module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine
public import OAI.NumberTheory.Langlands.ReelLive
public import OAI.NumberTheory.Langlands.Stock
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Factory
public import OAI.NumberTheory.Langlands.Roll.Play

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Bundle
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.MintSupply
import OAI.NumberTheory.Langlands.Plays
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCharacter.HaveCharacterClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveTailsClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveIntegral.Integral
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.PNT.ClosureEuler
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.WeilClosure

/-!
# Supply on towers

Assuming the P6 local spine.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open GaloisReciprocity HeckeLFunctions

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine]

attribute [local instance]
  HaveRestoration.proved HaveCharacter.proved haveTails HaveIntegral.proved
  EnoughSpectra.proved _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.waveTheory PNT.eulerPNT PNT.discBound weilFormula

theorem rollInput : Roll.Input T.K := by
  exact T.rollInput_of

theorem stock : Reel.Stock T.K := by
  let := T.rollInput
  exact T.stock_of

theorem print_factory : Probe.PrintFactory T.K := by
  exact Probe.factory T.stock

theorem exists_play : ∃ S : Roll T.K, S.Ready ∧ S.Play Param.ratEuler := by
  let := T.rollInput
  obtain ⟨S,h⟩ := Roll.Input.exists_ready (K := T.K)
  exact ⟨S,h,(Roll.Input.live h.records).play⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
