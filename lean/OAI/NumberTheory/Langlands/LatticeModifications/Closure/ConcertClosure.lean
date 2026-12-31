module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Piano
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Park
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mill
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.NeckClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BodyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ChartProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.NozzleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SealSource

/-! # Closing the well and tie services at the ordinary wellspring -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Wall Filter
open scoped AG.Concrete Concrete

public theorem concert : ∀ᶠ r in Reservoir.wellspring.full, r.Resounding ∧ r.Blooming := by
  filter_upwards [Reservoir.wellspring.fits] with r h
  have finale {R} (S : Shape R) :
      ∃ a : Aperture S, r.Ties a ∧
        ∀ ⦃U : Set (S.Panel → ℝ)⦄, IsCompact U → (∀ w ∈ U, S.ValidWidth w) →
          ∃ d : Depot S, d.Valid ∧ r.Shines a d U := by
    have := R.basisTheorem
    have := angleLawTheorem R
    have := plumbLaw S
    have := screenAPI R
    have := landAPI S
    have := crownAPI S
    have := neckAPI S
    have := Lintel.nozzleAPI S
    have := Lintel.harvestAPI S
    have := S.rateAPI_closed
    have := sourceAPI S
    exact Reservoir.finale S h
  exact ⟨fun S => (finale S).imp (fun _ => And.left), fun S => (finale S).imp (fun _ => And.right)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
