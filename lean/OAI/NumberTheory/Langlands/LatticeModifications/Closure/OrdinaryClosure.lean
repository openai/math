module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Skill
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BadgeFee
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricFlatClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WesterlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.LicensedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeProof

/-! # Power for ordinary postings -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall
open scoped AG.Concrete Concrete
open Crewed AG

attribute [local instance]
  chartedAPI linkAPI climateAPI airAPI plateauAPI landAPI
  Deck.lyricFlat westerlyLawTheorem motionAPI readingAPI tubeAPI

theorem ordinary (R : Roster) : Ordnance.Ordinary R := by
  constructor
  · intro S F C A t h X _ cal
    exact h.legible X cal (PlateauAPI.deck X.nice.toValid)
  · refine ⟨_, Sampling.creditService R, ?_⟩
    intro S F C A t h X _ cal
    exact h.empowers X cal (PlateauAPI.deck X.nice.toValid) _ fun a b => ⟨a,b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
