module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FilComparison

/-!
# Node: comparison of holomorphic and smooth forms
-/

public section

namespace OAI.NumberTheory.Transcendence.Analytic

open Form

/-- On complex manifolds, inclusion of holomorphic into smooth forms is
a filtered quasi-isomorphism. -/
class FilteredComparison : Prop where
  full (X : Type) [TopologicalSpace X] [Plots X] [CManifold X] :
    (shOfHol X).cxHom.Qiso
  fil (X : Type) [TopologicalSpace X] [Plots X] [CManifold X] (p : ℤ) :
    (shOfHolFil X p).Qiso

end OAI.NumberTheory.Transcendence.Analytic
