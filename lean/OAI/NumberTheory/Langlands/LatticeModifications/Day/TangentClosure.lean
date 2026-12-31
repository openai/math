module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Tangent
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Contour
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Sleigh
import OAI.NumberTheory.Langlands.LatticeModifications.Day.ArcadeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw.CyclonesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open Filigree _root_.Filter
open scoped AG.Concrete Concrete

theorem tangent [DayKit] :
    ∀ᶠ t in daytime, ∀ (o : Outpost t.W.bg) (l : t.S.Scope o.p),
      t.W.good o l → TangentKit o t.d (t.c.emblem l) := by
  let := Capsule.beaconAPI.{0}
  let := Wall.matchAPI
  filter_upwards [solarium,patrician] with t sol ptr o l g
  exact (ski sol g (ptr _ _ g) (Fleet.SweepLaw.cyclones (t.W.sweep o.p) l)).tangent

end OAI.NumberTheory.Langlands.LatticeModifications.Day
