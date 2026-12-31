module

public import Mathlib.Analysis.Complex.Basic

/-!
# Common shape of archimedean and nonarchimedean test-vector data

For the global Rankin--Selberg integrals we want to form families of local
Whittaker functions, without requiring a full topological tensor product.
At each place the vectors live in a representation; the Whittaker
functionals are continuous linear forms. Only certain vectors have to be
covered by the local integral identities (think: K-finite).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

/-- The local data used to form pure tensors automorphically.

Intended models:
* Nonarchimedean smooth representation (discrete topology, `test` always true).
* Smooth vectors in an archimedean Hilbert representation, `test` for K-finite. -/
structure Fiber (G : Type) [Group G] where
  V : Type
  [group : AddCommGroup V]
  [moduleV : Module ℂ V]
  [top : TopologicalSpace V]
  act : G →* Module.End ℂ V
  test : V → Prop

attribute [instance] Fiber.group Fiber.moduleV Fiber.top

end OAI.NumberTheory.Langlands.RS
