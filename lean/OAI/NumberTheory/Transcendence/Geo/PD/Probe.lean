module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
public import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
public import OAI.NumberTheory.Transcendence.Geo.Point.Power
public import OAI.NumberTheory.Transcendence.Geo.PD.Defs

/-! # The test model for a smooth pair

For Thom classes in codimension `a` we will test with the pair of
the origin in the product of `a` projective lines.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry.SFT

variable (S : Scheme.{0}) (a : ℕ)

/-- The projective line as an object of SFT. -/
abbrev pline := PSpace.rel (Fin 2) S

def plineZero : base S ⟶ pline S :=
  ⟨ProjectiveLine.zero S, ProjectiveLine.center_π S 0⟩

/-- The product of projective lines. -/
abbrev probe := (pline S).power a

def probeZero : base S ⟶ probe S a :=
  powerLift fun _ => plineZero S

end AlgebraicGeometry.SFT
