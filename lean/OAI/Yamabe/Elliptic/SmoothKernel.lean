module

public import OAI.Yamabe.Manifolds.Bundle.VectorBundle
public import Mathlib.LinearAlgebra.Span.Defs

namespace OAI

public section

namespace Yamabe.Elliptic

open Yamabe.Manifolds

variable {X V W : Type} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Zero W]

/-- Smooth kernel. For a linear operator, consists of smooth fields with `D u = 0`. -/
@[expose] noncomputable def smoothKernel (P : VectorBundle X V) (D : (X → V) → X → W) : Submodule ℝ (X → V) :=
  Submodule.span ℝ {u | P.SmoothSection ⊤ u ∧ D u = 0}

end Yamabe.Elliptic

end

end OAI
