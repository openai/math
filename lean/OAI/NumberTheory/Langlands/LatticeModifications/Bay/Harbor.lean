module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Byte
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordAPI.BoxChord
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Cyclones
public import OAI.NumberTheory.Langlands.LatticeModifications.SweepBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Bend
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.PlaneProof
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Sails
import OAI.NumberTheory.Langlands.LatticeModifications.BayMoor
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Peg
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.TubeProof

/-!
# Feeding the raw bay
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Worth

variable {F : Type} [Field F] [NumberField F]
  {p : Nat.Primes} {S : FieldSetup F} {l : S.Scope p}
  [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {H : Fleet R p}
  [Serre.Available.{0}]

private lemma sails [Wall.MatchAPI] [BeaconAPI.{0}] (box : Wall.Scene.BoxChordAPI)
    (cyc : H.Cyclones.{0} l) : Sails H l where
  tip := by
    intro d A z w v sub neutral o native
    have gales := cyc d.U (fun i => (d.q i).vox) (fun i => (d.member i).has)
      _ _ (legitimate sub) ⊤
    exact (Anchor.hasSpike box ⟨1,one_pos, Filter.Eventually.of_forall
      fun i => (d.width i).ge⟩ neutral o native).tip gales

theorem harbor [Wall.MatchAPI] [BeaconAPI.{0}] [HaveTrajectory] [ShellAPI]
    (box : Wall.Scene.BoxChordAPI) (cyc : H.Cyclones.{0} l)
    (api : Wall.Scene.BendAPI)
    (bas : Bases H l) (snacks : Snacks H l) : Stock H l := by
  have spar := (sails box cyc).spar
  have bend := spar.bends
  exact ⟨fun _ => {
    cone := cone bas bend
    bite := bite bas snacks
    beats := fun g ha _ _ _ _ h =>
      ferry _ slide_ferries ha.sane.diff g (glide_beats h)
    yew := fun g _ => spar.yewLaw bas g
    pledge := pledge bas bend
    plane := planeLaw api cyc bas
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
