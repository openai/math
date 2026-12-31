module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Setup

import OAI.NumberTheory.Langlands.LatticeModifications.CrystallineClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Floor
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Assemble
import OAI.NumberTheory.Langlands.AG.SceneClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type}

namespace Orbits

variable [Fintype E] (σ : Equiv.Perm E) (w : List (Step n E))

theorem preparation : Preparation p k σ w := by
  have := Grass.api
  have := sceneAPI k
  exact prepare p k σ w

/-- Paper 4, orbit estimate `thm:orbit`. -/
theorem orbit_theorem : OrbitTheorem p σ w := by
  have := Grass.api
  apply assemble p σ w (arithmetic_theorem ..)
  intro K _ _ _
  exact
    { scene := sceneAPI K
      pad := StageHeight.padDimAPI p
      floor := fun t h => (atlas_height t h).scene
      group := fun t _ => (actor_height p K n E t).scene
      dim_actor := fun t _ => (actor_height ..).dimension }

end Orbits

variable (n E)

theorem orbitLow [Finite E] : OrbitLow p k n E := by
  let := Fintype.ofFinite E
  constructor
  intro σ w
  obtain ⟨_,_,h⟩ := (Orbits.orbit_theorem p σ w).uniform
  exact ⟨_, fun l hl => (h l hl k).2.1⟩

namespace Concrete
attribute [scoped instance] orbitLow
end Concrete

end OAI.NumberTheory.Langlands.LatticeModifications
