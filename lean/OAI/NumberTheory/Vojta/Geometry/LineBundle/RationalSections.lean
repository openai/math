module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField

/-!
# Rational sections of line bundles

On an integral scheme `X`, with a line `L` in Transcendence's model (stalkwise
framing), rational sections are simply elements of `X.Fn` (taken in the
given framing at the generic point).

`L.coeff x` computes change of frame from the generic point to x.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0}) [IsIntegral X]

def fnLocal (x : X) : Subring X.Fn :=
  (X.toFn x).range

lemma toFn_mem (x : X) (y : X.Os x) : X.toFn x y ∈ X.fnLocal x :=
  ⟨y, rfl⟩

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Scheme.{0}} [IsIntegral X] (L : X.Line)

/-- Change-of-frame coefficient from the generic point to x. A rational section f
represented in the generic framing is represented in the framing of the stalk at x
by `L.coeff x * f`. -/
def coeff (x : X) : X.Fn :=
  let u := (L.exists_frame' x).choose.val
  X.toFn x (u x) / X.atGen u

/-- Rational section regular at x. -/
def Regular (x : X) (f : X.Fn) : Prop :=
  L.coeff x * f ∈ X.fnLocal x

end OAI.NumberTheory.Transcendence.LineBundle
