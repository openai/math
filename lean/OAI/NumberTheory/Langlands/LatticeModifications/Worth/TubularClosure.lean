module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Tubular
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.TubeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw.CyclonesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof

/-! # Tube law -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

variable [GenericKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {H : Fleet R p}
  {S : FieldSetup F}

theorem tubular (sweep : H.SweepLaw.{0}) (l : S.Scope p) :
    H.Tubular l := by
  have := Wall.matchAPI
  have := Capsule.beaconAPI.{0}
  intro I U ci y r T A v val thick i w neutral ordinary native cv
  exact (Anchor.hasSpike Wall.Scene.boxChordAPITheorem thick neutral ordinary native).tip
    (sweep.cyclones l U T.D T.has r A val ⊤)

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
