module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Defs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs

/-! # Relative strict normal crossings

The divisor is encoded by a finite family of ideal sheaves. Labels may be
disconnected or empty; each individual closed subscheme must locally be
a coordinate divisor, and at any point all the labels whose supports meet
it must use distinct coordinates in a common system over the base.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type*}

/-- Relative strict normal crossings (including smoothness of `f`). -/
structure SNC (f : X ⟶ S) (D : ι → X.IdealSheafData) : Prop where
  finite : Finite ι
  smooth : Smooth f
  fg (i : ι) : (D i).FG
  coord (x : X) : ∃ z : {i // x ∈ (D i).support} → X.Os x,
    f.Coord x z ∧ ∀ i : {i // x ∈ (D i).support}, (D i).stalk x = Ideal.span {z i}

end AlgebraicGeometry.Scheme.Hom
