module

public import OAI.NumberTheory.Langlands.TwistPQ
import OAI.NumberTheory.Langlands.LatticeModifications.Pavilion
import OAI.NumberTheory.Langlands.AG.Concrete.PavilionClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-! # Closure for twists of the standard atlas -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (n : ℕ) (E : Type) [Finite E]

@[scoped instance] theorem twistPQAPI : uAtlas.TwistPQAPI p k n E := by
  have := ampleAPI
  have := Grass.api
  have := chartedAPI k
  exact uAtlas.twistPQ ..

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
