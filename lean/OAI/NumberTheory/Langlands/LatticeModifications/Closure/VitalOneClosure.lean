module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.VitalOne
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Audible
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Kindle
import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.License.Licensed
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TransitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BallChordClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw.CyclonesClosure

/-!
# Vitality at width one

Like `VitalClosure`, specializing the activation argument of
`../Campaign/VitalProof` to that width, irrespective of `Strong`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Scene Sampling Filter Campaign _root_.Topology Gale FieldSetup

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

theorem Closure.vitalOne [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{u}]
    {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
    (rig : f.Rigorous) (sw : f.SweepLaw.{u}) (l : S.Scope p) :
    f.VitalOne.{u} l := by
  let := haveTrajectory
  let := ShellProof.shellAPI
  let := Gale.tuningAPI
  let := Wall.matchAPI
  let := Sampling.rippleAPI.{u}
  let := Capsule.beaconAPI.{u}
  obtain ⟨_,issues⟩ := rig.boxLaw sw l
  intro I U _ y r C _ _ _ _ _ _ _ _ _ D has v P A valid hc _ w
  have tre : Treasurer r A v ((r.capsule D (f.gears S.chassis) P A).dialTone hc v) := by
    choose q hq eq using fun i => rig.member (has i)
    have : ∀ i, Subsingleton (Eval (C i)) := fun i => (hq i).scalar
    have eq : (fun i => (q i).vox) = D := funext eq
    subst D
    exact (issues r q v hq (Skyfall.thick_lim w one_pos) P).treasurer valid
  have aud := Capsule.audible v hc
    (Station.chimes D _ P valid
      (Eventually.of_forall fun i => (rig.consistent (has i)).choir))
    (sw.cyclones l U D has r A valid P)
  exact aud.hot tre Wall.Scene.ballChordAPITheorem w

end OAI.NumberTheory.Langlands.LatticeModifications
