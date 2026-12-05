module

public import OAI.Yamabe.Manifolds.LaplacianOperators

namespace OAI

/-!
# Resolvent on sections
-/

@[expose] public section
noncomputable section
namespace Yamabe.Continuation.ResolventProbe
open Manifolds

variable {X E V : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Shifted negative Laplacian, on sections in the chosen pointwise frames. -/
def Helmholtz (P : VectorBundle X V) (g : Riemannian X) (A : VectorConnection X V) (ε : ℝ)
    (u : X → V) : X → V :=
  u - ε • P.laplacian g A u

open Classical in
/-- Resolvent: a classical solution, or zero if none. -/
@[irreducible] def resolvent (P : VectorBundle X V) (g : Riemannian X) (A : VectorConnection X V) (ε : ℝ)
    (f : X → V) : X → V :=
  if h : ∃ u, P.SmoothSection 2 u ∧ Helmholtz P g A ε u = f then h.choose else 0

end Yamabe.Continuation.ResolventProbe

end

end

end OAI
