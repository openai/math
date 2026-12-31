module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Primed
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Toss

/-!
# Solver for Whistle

Given theorem licenses, at a backed Era seed we have
Calories and Reckons; hence Salad.
This closes the Unary supply of Terminus.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide XP
open scoped Ac

variable [Serre.Available.{0}]
variable [OpenWater] [HarborCore] [Service] [Bare.Hand] [Illumination]

theorem solve : Whistle := by
  apply whistle signalLaw
  intro K _ I σ x t U F m k p s h g
  obtain ⟨vol,cal,-⟩ := h.calories
  refine ⟨vol,cal.salad g.choose_spec.aboard.toFoundation.wealth g.reckons.reckons ?_⟩
  intro i
  have d := g.choose_spec.age.lamp i
  change ∀ X, (x i).lamp.ν X = len _ X
  intro X
  rw [Lamp.ν,d.factor,one_mul,Lamp.deep,d.dark,Mor.range_zero]
  simpa using (len _).sb_add_quot (⊥ : Sb X)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
