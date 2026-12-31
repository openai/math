module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Strays
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.Wand.ArrayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wand.BowlClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.HoneyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.GlintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Separation at a strong split prime

Closure. Dependencies on glint/hopper, vessel, terrain, and pair-meter closures.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand

open ArithmeticIntersections Arith

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  [HaveSun] [Wires.ExtensionKit.{0,0}]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

theorem strays (W : Palace S) [W.Excellent] (hs : S.Strong p)
    (e : (W.B.prime p).Eval) : Strays S (W.o p e) := by
  have rig := W.rigorous p
  have has : (W.fleet p).has (W.o p e).vox := (W.member p e).has
  suffices sat : Saturates S (W.o p e) by
    intro l l' y t t' I U f A z
    exact separate (f := W.fleet p) sat has vessel (Hive.honeyFee rig S)
  have law := rig.rankLaw has
  constructor
  · intro I U l y r A hr P
    exact hr.capsule_valid (fun _ => law) _ _
  · intro I U ci l y r A hr P slot ord live ρ w pos le lt
    exact arrays (f := W.fleet p) (Closure.hopper rig (W.sweep p) hs l)
      r (C := fun _ => (W.o p e).C) (fun _ => (W.o p e).vox)
      (fun _ => has) slot hr ord live (hr.capsule_valid (fun _ => law) _ _)
      pos le lt

end OAI.NumberTheory.Langlands.LatticeModifications.Wand
