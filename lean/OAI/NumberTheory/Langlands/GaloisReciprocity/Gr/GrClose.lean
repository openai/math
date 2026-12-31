module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Conclude
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.AmpClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Spindle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Average
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorTheory.ColorFinal

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.API

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Arith Mixed

theorem grAPI : API := by
  let := HaveTiltTrick.proved
  let := HaveCanSpec.proved
  let := haveGroupingKit
  let := haveHorizonFrob
  let := GoodModelAPI.proved
  let := LimitSpecAPI.proved
  let := EpochAmplification.proved
  let := Finish.haveSpindle
  let := Finish.avgHubAPI
  let := ColorTheory.proved
  apply conclude
  have kg : ∀ R : Arith, R.GroupingKit := HaveGroupingKit.grouping
  refine takeoff kg (fun B _ _ h => h.closes ?_)
  exact {
    bot := rfl
    good := fun _ => Base.Regular.pal_good B _ HaveCanSpec.good
    groups := fun _ _ e v => (B.groups_fin e v).canSpec
    prime := fun _ p => (B.groups_prime _ p).canSpec }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
