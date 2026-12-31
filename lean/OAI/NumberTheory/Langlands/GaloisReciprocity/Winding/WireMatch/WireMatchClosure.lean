module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostTransfer
public import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WireMatch
import OAI.NumberTheory.Langlands.ArtinLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.AmpClosure
import OAI.NumberTheory.Langlands.Port.PortObserveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

/-!
# Closure for WireMatch
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections

theorem WireMatch.proved (B : Base) [B.Valid] : WireMatch B := by
  have := Arith.HaveCanSpec.proved
  have := Arith.haveGroupingKit
  have := haveHorizonFrob
  have := Arith.HaveTiltTrick.proved
  have := Port.observe
  have := EpochAmplification.proved
  intro _ _ _ _
  exact wireMatch B B.valid_artin B.horizon_artin

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
