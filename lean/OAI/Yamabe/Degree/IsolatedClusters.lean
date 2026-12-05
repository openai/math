module

public import Mathlib.Topology.Compactness.Compact

namespace OAI

/-!
# Persistence of isolated clusters: upper compactness at a parameter

`UpperCompact k p` is upper semicontinuity of the set-valued function `k` at
`p`, together with compactness of the fiber `k p`. This notion describes
compactness for variable solution sets. For sequences in metric spaces it says
any sequence of elements of the moving fiber, at parameters converging to `p`,
has a subsequential limit in the fiber at `p`.

Together with the tube lemmas below, this lets one perturb or run homotopies
without controlling the whole solution space: compactness only has to hold in an
isolating neighborhood of the cluster being counted.
-/

@[expose] public section

open Set Filter Topology

namespace Yamabe.Degree

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- "Compact and upper semicontinuous" at a single parameter value. -/
def UpperCompact (k : P → Set X) (p : P) : Prop :=
  IsCompact (k p) ∧ ∀ U : Set X, IsOpen U → k p ⊆ U → ∀ᶠ q in 𝓝 p, k q ⊆ U

end Yamabe.Degree

end

end OAI
