module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Rope
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Wind
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.MoveClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw.CyclonesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TransitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SatProof
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof
import OAI.AlgebraicGeometry.Langlands.Berk.Levels

/-!
# Access to wind in rigorous sweeping fleets
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anchor

open AlgebraicGeometry.Langlands

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]

theorem windLaw [HaveLocale] {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {L : LabelKit} {A : RateAtlas L}
    {f : Fleet A p} (hs : S.Strong p) (hf : f.Rigorous)
    (sweep : f.SweepLaw.{0}) (l : S.Scope p) :
    Anchor.Wind f l := by
  have := Capsule.beaconAPI.{0}
  have := Wall.matchAPI
  have := Wall.satAPI
  have := l.escapeAPI
  have := Gale.shuntingAPI
  have := ShellProof.shellAPI
  have := haveTrajectory
  have sq : Squared f l := squared l.kinematics l.detection hf
  intro L' b p hb
  exact wind (fun _ _ h => Berk.Covered.mem_inner h)
    Wall.Scene.boxChordAPITheorem hs sq (sweep.cyclones l) hb

end OAI.NumberTheory.Langlands.LatticeModifications.Anchor
