module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hopper
public import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SconceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.LightsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Beam

/-!
# Linear-depth unary saturation closure

Uses the ordinary case of the witness supply for unary saturation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {N : LabelKit} {R : RateAtlas N}
  {f : Fleet R p}

theorem hopper (rig : f.Rigorous) (sw : f.SweepLaw.{0})
    (hs : S.Strong p) (l : S.Scope p) :
    f.Hopper l := by
  have := haveTrajectory
  have := haveLocale
  have := Campaign.warrantLaw_supply.{0,0}
  have := ShellProof.shellAPI
  intro I U ci y r C ab dep m len co se ta st wi D v P A has n valid
  exact (sconceLights rig sw hs l).hopper rig r D has n valid

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
