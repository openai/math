module

public import OAI.Yamabe.Manifolds.Bundle.Connection
public import Mathlib.Analysis.Convex.Basic

namespace OAI

/-!
# Parallel transport: definitions

`P.parallelTransport A γ` is transport from `γ 0` to `γ 1`, `P.parallelTransportAlong A γ a b` from
`γ a` to `γ b`. Transport is represented by a single group element
in pointwise frames (as in the definition of Bundle); it acts by left
multiplication in the fiber. Thus for sequential transport, the later
element is on the left.

Transport requires a C¹ path on the closed interval. Use products to
express transport along piecewise C¹ paths.
-/

@[expose] public section

noncomputable section

open Set

namespace Yamabe.Manifolds.Bundle

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

/-- A parallel frame for a connection. Use on UniqueDiffOnLeaves domains. -/
structure Parallel (P : Bundle X G) (A : Connection X G) (f : X → G) (s : Set X) : Prop where
  smoothFrameOn : P.SmoothFrameOn 1 f s
  potential : ∀ x ∈ s, P.potentialWithin f A s x = 0

/-- A parallel frame along a curve. -/
abbrev Horizontal (P : Bundle X G) (A : Connection X G) (γ : ℝ → X)
    (f : ℝ → G) (I : Set ℝ) : Prop :=
  (P.pull γ).Parallel (Connection.pullWithin γ I A) f I

open Classical in
/-- Parallel transport between any two times (junk off regular inputs). -/
def parallelTransportAlong (P : Bundle X G) (A : Connection X G) (γ : ℝ → X) (a b : ℝ) : G :=
  if a = b then 1
  else
    letI : Nonempty G := ⟨1⟩
    epsilon fun z => ∃ f, P.Horizontal A γ f (uIcc a b) ∧ z = f b * (f a)⁻¹

/-- Parallel transport from time 0 to time 1. -/
abbrev parallelTransport (P : Bundle X G) (A : Connection X G) (γ : ℝ → X) : G :=
  P.parallelTransportAlong A γ 0 1

/-- Standard hypotheses for parallel transport on an interval. -/
structure AdmissiblePath (P : Bundle X G) (A : Connection X G) (γ : ℝ → X) (I : Set ℝ) : Prop where
  smooth_path : SmoothOn 1 γ I
  exists_connection_domain : ∃ s, UniqueDiffOnLeaves s ∧ P.RegularOn 1 s ∧ P.SmoothConnectionOn 0 A s ∧ MapsTo γ I s

/-- Radial gauge based at `c` (in a vector space). -/
def radial (P : Bundle E G) (A : Connection E G) (c x : E) : G :=
  P.parallelTransport A (AffineMap.lineMap (k := ℝ) c x)

end Yamabe.Manifolds.Bundle

end

end

end OAI
