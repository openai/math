module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
public import OAI.Analysis.Langlands.PSquare.SquareHilbert

/-! The unary trace law. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

open Analysis.Langlands
open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (l : U.Leaf V) (deg : P →ₗ[ℝ] ℝ)

/-- Lift on the trace hyperplane, necessity for a global lift. -/
structure TraceLaw : Prop where
  injective : Function.Injective l.tensor
  attain {t p} : PSquare.trace t = deg p → (t,p) ∈ l.domain
  necessary {t p d} : U.ext.Global (l.label (t,p)) d → PSquare.trace t = deg p

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
