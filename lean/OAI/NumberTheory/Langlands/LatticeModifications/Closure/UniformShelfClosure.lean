module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shelf
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mill
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ChartProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.NozzleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UniformSourceAPI.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UniformSeal

/-!
# Uniform version of stocked reservoir closure

Sibling to ShelfClosure; uses uniform aperture from the family method.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Wall Filter
open scoped AG.Concrete Concrete

public theorem uniform_stocked : ∀ᶠ r in Reservoir.wellspring.full,
    ∀ {R : Roster} (S : Shape R), ∃ a : Aperture S, (∀ x y, a.rate x = a.rate y) ∧ r.Stocks a := by
  filter_upwards [Reservoir.wellspring.fits] with r h
  intro R S
  by_cases tun : ∃ A : Ordnance S, A.Tuned
  · have := uniformSourceAPI S
    obtain ⟨a, W, const, _, s⟩ := UniformSourceAPI.supply tun
    refine ⟨a, const, ?_⟩
    have := R.basisTheorem
    have := angleLawTheorem R
    have := plumbLaw S
    have := Lintel.nozzleAPI S
    have := Lintel.harvestAPI S
    have := S.rateAPI_closed
    intro A t ν e ac μ m
    obtain ⟨p, src⟩ := s A t e
    obtain ⟨f, belt⟩ := h.takes ac
    exact ⟨p, src.sells e (Ordnance.photo f belt (h.average ac) m t).2.2⟩
  · exact ⟨⟨fun _ => 1, fun _ => zero_lt_one⟩, fun _ _ => rfl,
      fun {A} t => (tun ⟨A,t⟩).elim⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
