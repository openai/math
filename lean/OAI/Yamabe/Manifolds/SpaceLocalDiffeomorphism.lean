module

public import OAI.Yamabe.Manifolds.Space.Smoothness

namespace OAI

/-!
# Pointwise local diffeomorphisms

`LocalInverseAt n f g x` says that near `x`, the maps `f` and `g` are inverse $C^n$.
`LocalDiffeomorphismAt n f x`: `f` has such a local inverse. `LocalInverseWithin n f g s t x`: same,
as germs relative to `s` and `t`, with center `x ∈ s`.

See `OAI.Yamabe.Manifolds.AtlasLocalCharts` for API.
-/

@[expose] public section

open Set Filter Topology

namespace Yamabe.Manifolds

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Space X] [Space Y]

/-- Inverse smooth germs at a point. -/
structure LocalInverseAt (n : ℕ∞) (f : X → Y) (g : Y → X) (x : X) : Prop where
  smoothAt : SmoothAt n f x
  inv_smoothAt : SmoothAt n g (f x)
  left : ∀ᶠ z in 𝓝 x, g (f z) = z
  right : ∀ᶠ w in 𝓝 (f x), f (g w) = w

/-- The germ at `x` is a diffeomorphism. -/
def LocalDiffeomorphismAt (n : ℕ∞) (f : X → Y) (x : X) : Prop :=
  ∃ g : Y → X, LocalInverseAt n f g x

/-- Inverse smooth germs of maps between sets `s` and `t` (for smoothness
within these sets), centered at `x ∈ s` and `f x ∈ t`. -/
structure LocalInverseWithin (n : ℕ∞) (f : X → Y) (g : Y → X) (s : Set X) (t : Set Y) (x : X) :
    Prop where
  mem : x ∈ s
  smoothWithin : SmoothWithin n f s x
  inv_smoothWithin : SmoothWithin n g t (f x)
  maps : ∀ᶠ z in 𝓝[s] x, f z ∈ t
  inv_maps : ∀ᶠ w in 𝓝[t] (f x), g w ∈ s
  left : ∀ᶠ z in 𝓝[s] x, g (f z) = z
  right : ∀ᶠ w in 𝓝[t] (f x), f (g w) = w

end Yamabe.Manifolds

end

end OAI
