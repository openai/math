module
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AgencyDay
import OAI.NumberTheory.Langlands.LatticeModifications.StageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CoastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.EncoreDay
import OAI.NumberTheory.Langlands.RankQuotClosure

/-! # Gig Gala closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticShtukas.Gig _root_.Filter
open scoped AG.Concrete Concrete
variable [DayKit]

theorem gala :
    ∀ᶠ t in daytime, Gala t.W t.d := by
  filter_upwards [agency, stage_booking] with t a k
  have := Cuisine.Tide.coast
  refine {
    agency := a
    ready := t.W.foundryReady
    stage := stageKit
    rank := rankQuotients
    cable := cableKit
    movie := Stereo.movie _
    solver := Cuisine.Tide.solver
    coast := Cuisine.Tide.coast
    pol := fun _ _ => ⟨(t.W.brightAll ..).full, (t.W.fit ..).back⟩
    scala := ?_
  }
  intro p hp e l
  obtain ⟨h,sx,m⟩ := k p hp e l
  exact fun w pos => (m.encore w pos).toTroupe

end OAI.NumberTheory.Langlands.LatticeModifications.Day
