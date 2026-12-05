module

public import OAI.Yamabe.Manifolds.Model
public import OAI.Yamabe.Fredholm.Orientation
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

/-!
# Manifold orientations: definitions

For a space `X` with model tangent `E` (in the finite-dimensional manifold
applications), an orientation is a `LinearOrientation E` at each point. `RegularOn`
means that, at each point, pushing these orientations forward to the
point's coordinate chart gives a germ-constant orientation.

Leafwise convention: the orientation is of the leaf tangent; continuity
is required jointly, just as for other geometric data. We also allow any
subset of definition of the orientation, again as for other data (forms,
metrics, ...).

For a map `f : X → Y` between manifolds of equal dimension:

* `Orientation.pullWithin p f s` pulls back the orientation `p` of `Y` to `s` (via
  inverse within derivative, assuming it is everywhere defined and bijective).
* `Orientation.PreservesOrientationOn o p f s` states positivity with respect to the two given
  orientations: the derivative within `s` is an orientation-preserving isomorphism.

All definitions are totalized.
-/

@[expose] public section

noncomputable section

open Filter Topology
open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe.Fredholm.LinearOrientation

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pushforward by a continuous linear isomorphism (given as CLM);
junk when not bijective. -/
def cmap (L : V →L[ℝ] W) : LinearOrientation V →ₛ LinearOrientation W :=
  fmap L.toLinearMap

/-- Positivity as an isomorphism of oriented spaces. -/
def Pos (o : LinearOrientation V) (p : LinearOrientation W) (L : V →L[ℝ] W) : Prop :=
  Function.Bijective L ∧ cmap L o = p

open Classical in
/-- The sign of a frame, or zero if degenerate. -/
def sgn (o : LinearOrientation V) {n : ℕ} (e : (Fin n → ℝ) →L[ℝ] V) : ℝ :=
  if Function.Bijective e then ((cmap e (standard n) /ₛ o : ℤˣ) : ℤ)
  else 0

end Yamabe.Fredholm.LinearOrientation

namespace Yamabe.Manifolds

/-- A field of orientations. -/
abbrev Orientation (X : Type*) {E : Type*}
    [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := X → LinearOrientation E

namespace Orientation

variable {X Y E F : Type*}
  [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Positive on a set. -/
def PreservesOrientationOn (o : Orientation X) (p : Orientation Y) (f : X → Y) (s : Set X) : Prop :=
  ∀ x ∈ s, LinearOrientation.Pos (o x) (p (f x)) (diffWithin f s x)

abbrev PreservesOrientation (o : Orientation X) (p : Orientation Y) (f : X → Y) : Prop :=
  PreservesOrientationOn o p f Set.univ

/-- Constant orientation on a vector space. -/
def const (o : LinearOrientation E) : Orientation E :=
  fun _ => o

/-- Standard orientation of the real line. -/
def real : Orientation ℝ :=
  const LinearOrientation.real

/-- Product manifold orientation. -/
def prod (o : Orientation X) (p : Orientation Y) : Orientation (X × Y) :=
  fun xy => LinearOrientation.prod (o xy.1) (p xy.2)

/-- Pullback via the within derivative. -/
def pullWithin (p : Orientation Y) (f : X → Y) (s : Set X) : Orientation X :=
  fun x => (LinearOrientation.cmap (diffWithin f s x)).symm (p (f x))

abbrev pull (p : Orientation Y) (f : X → Y) : Orientation X :=
  pullWithin p f Set.univ

/-- Orientation from a soldering with an oriented vector space. -/
def ofCLM (o : LinearOrientation F) (θ : X → E →L[ℝ] F) : Orientation X :=
  fun x => (LinearOrientation.cmap (θ x)).symm o

/-- Continuity (local constancy in charts) within at. -/
def RegularWithin (o : Orientation X) (s : Set X) (x : X) : Prop :=
  ∀ᶠ y in 𝓝[s] x, LinearOrientation.cmap (diff (coord x) y) (o y) = o x

/-- Continuity on a set. -/
def RegularOn (o : Orientation X) (s : Set X) : Prop :=
  ∀ x ∈ s, RegularWithin o s x

abbrev Regular (o : Orientation X) : Prop :=
  RegularOn o Set.univ

end Orientation

end Yamabe.Manifolds

end

end

end OAI
