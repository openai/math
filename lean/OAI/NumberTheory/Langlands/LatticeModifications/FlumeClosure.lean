module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flume
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-!
# Global Chow data from concrete choices

For closures only. Exposes a concrete Flume, definitionally compatible
with the AG concrete data. Typical use in a closure:

    open scoped `OAI.NumberTheory.Langlands.AG.Concrete` `Concrete`

No need to activate the scope `Flume` in this setting.
Import specific AG closure modules (usually privately) as needed if
more than goodness of a point is required.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space
open scoped AG.Concrete

namespace Concrete

variable (k : Type) [Field k]

open scoped Flume in
@[scoped instance 100]
theorem wetConcrete [IsAlgClosed k] {p : ℕ} [CharP k p] [Fact p.Prime] : Flume.Wet k :=
  inferInstance

@[scoped instance 100]
theorem chowFieldWet [w : Flume.Wet k] : ChowField k := by
  let := w.closed
  let := w.prime
  exact ⟨w.prime, inferInstance⟩

@[scoped instance]
theorem goodPtConcrete [ChowField k] : Good (pt k) := by
  infer_instance

end Concrete

open scoped LatticeModifications.Concrete

abbrev concreteFlume : Flume where
  pool k := { good := Concrete.goodPtConcrete k }

namespace Concrete
attribute [scoped instance 100] concreteFlume
end Concrete

end OAI.NumberTheory.Langlands.LatticeModifications
