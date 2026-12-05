module

public import OAI.Yamabe.Fredholm.Orientation
public import Mathlib.Analysis.Normed.Module.Basic

namespace OAI

/-!
# Convergence of oriented finite-dimensional subspaces
-/

@[expose] public section

namespace Yamabe.Fredholm

open Filter
open scoped Topology

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convergent family of trivializations for subspaces `Ks x`, with limit `K`. -/
structure SubspaceFrame (l : Filter X) (Ks : X → Submodule ℝ E) (K : Submodule ℝ E) where
  finite_dimensional : FiniteDimensional ℝ K
  map : ∀ x, K →ₗ[ℝ] Ks x
  bijective : ∀ᶠ x in l, Function.Bijective (map x)
  converges : ∀ v : K, Tendsto (fun x => (map x v : E)) l (𝓝 (v : E))

/-- Convergence of finite-dimensional oriented subspaces. -/
def SubspaceLimit (l : Filter X) (Ks : X → Submodule ℝ E) (os : ∀ x, LinearOrientation (Ks x))
    (K : Submodule ℝ E) (o : LinearOrientation K) : Prop :=
  ∃ c : SubspaceFrame l Ks K, ∀ᶠ x in l, LinearOrientation.fmap (c.map x) o = os x

end Yamabe.Fredholm

end

end OAI
