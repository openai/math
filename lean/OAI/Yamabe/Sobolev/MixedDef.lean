module

public import OAI.Yamabe.Sobolev.MixedCoreDef

namespace OAI

/-!
# Mixed local Sobolev plots

`MixedRegularityWithin n m f s p x` describes `f : P → X → Y` near `(p, x)` as an `n`-times
smooth family in the parameter `P`, taking values in Sobolev maps of order
`m` in the space variable `X`. The set `s` restricts the parameter variable
(as with `SmoothWithin`, including the point itself even if `p ∉ s`). The target can
be an arbitrary Manifolds space `Y`.

The intended applications have `X` a Manifolds manifold of dimension at
most 4 (possibly with boundary), and `m ≥ 16`.
-/

@[expose] public section

open Yamabe.Manifolds
open Set Filter Topology
open scoped ENat

namespace Yamabe.Sobolev

variable {P X Y : Type*}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace X] [Space X]
  [TopologicalSpace Y] [Space Y]

/-- Single-point criterion at `p ∈ s`: locally factor through finite-dimensional
mixed fields `g` together with an auxiliary parameter `h`.

The auxiliary parameter, which may itself be infinite-dimensional,
lets us postcompose with arbitrary smooth maps without penalizing
parameter differentiability. -/
inductive MixedGerm (k m : ℕ) (f : P → X → Y) (s : Set P) (p : P) (x : X) : Prop
| mk {B : Type} [TopologicalSpace B] [Space B]
     {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
     {h : P → B} {g : P → X → E} {t : Set (B × E)} {F : B × E → Y}
     (param : Space.Fits k h s p)
     (field : LocalProfiles k m g s p x)
     (post : Space.Fits (k + m) F t (h p, g p x))
     (factor : ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x),
       (h z.1, g z.1 z.2) ∈ t ∧ F (h z.1, g z.1 z.2) = f z.1 z.2)

structure MixedRegularityWithin (n : ℕ∞) (m : ℕ) (f : P → X → Y) (s : Set P) (p : P) (x : X) :
    Prop where
  test : ∀ᶠ z in 𝓝[insert p s ×ˢ univ] (p, x), ∀ k : ℕ, k ≤ n → MixedGerm k m f (insert p s) z.1 z.2

abbrev MixedRegularity n m (f : P → X → Y) (p : P) (x : X) := MixedRegularityWithin n m f univ p x

attribute [jet_goal f 2] MixedRegularityWithin
attribute [jet_abbrev] MixedRegularity

end Yamabe.Sobolev

end

end OAI
