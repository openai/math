module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.StageAPI
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.SensorClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Boxing.Provision
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TransitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BallChordClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.LayoutClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesClosure

/-!
# Activation and budget supply
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

attribute [local instance]
  haveTrajectory ShellProof.shellAPI Campaign.haveLayout
  Capsule.beaconAPI Gale.tuningAPI Sampling.rippleAPI Wall.matchAPI

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  [Serre.Available.{0}] [LMS.CompletionTheory.{0}]

theorem powered (a : Trial w) (tune : w.Tuned)
    (hr : f.Rigorous) (run : f.Runs) (sweep : f.SweepLaw.{0}) :
    Powered a f := by
  refine ⟨Ramp.nonempty a, ?_⟩
  have box : Boxing w f := ⟨⟨_, hr.boxLaw sweep⟩, fun _ => hr.radio sweep _⟩
  obtain ⟨τ, h⟩ := box.provision hr a
  refine ⟨τ, fun x => ?_⟩
  have t : x.Tuneful := fun i => hr.rankLaw (x.has i)
  exact ⟨t, h x t, x.hot hr t Wall.Scene.ballChordAPITheorem tune (Sweep.sensors hr run x)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
