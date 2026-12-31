module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralRelPic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Gala
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.DropClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ProperDescentClosure

/-!
# Integral relative Picard: closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG

attribute [local instance]
  Concrete.dropAPI ampleAPI chartedAPI Grass.api properDescent

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  [IsAlgClosed k]

theorem integralRelPicAPI : IntegralRelPicAPI p k := by
  have := ZeroCast.charP k p
  have t := Fringe.teamLaw p k
  constructor
  · exact ⟨⟨Fringe.delta, fun h => t.down h, fun h j => t.plus h j,
      fun h _ u => t.base_change h u⟩⟩
  · intro X G n s _ _ L M l _ _ h
    obtain ⟨P,a,b⟩ := Fringe.common l
    exact t.two a b (fun u _ _ w z => h u (.trans w.walk z.walk.symm))

end OAI.NumberTheory.Langlands.LatticeModifications
