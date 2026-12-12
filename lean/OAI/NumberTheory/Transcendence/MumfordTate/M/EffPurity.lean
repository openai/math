module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffExternal
public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffTheorem

/-!
# Test for using the pure measurement algorithm
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

open Effective Deep Measurement

open scoped Classical in
structure PurityTest : Prop where
  internal : Can (INPUT n : EFI, ALL X : Sys ⊥ n,
    sysPeriodData (Geometric comparisonPP) ⊥ X ⟶ₑ
    getE (PurePart comparisonPP X))
  external : Codec.Algorithm (External.input comparisonPP) (fun x =>
    .bool (decide (PurePart comparisonPP x.X)))

end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm
