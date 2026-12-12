module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.CMAPI
public import OAI.NumberTheory.Transcendence.Geo.An.Immersion
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Connected canonical model over the algebraic numbers

For the jets theorem, working over k = algebraic numbers. An abstract
domain will be realized by any slice of Siegel space. Only the k-variety
is at issue (not descent to a reflex field). We characterize the connected
component over k as a smooth quasi-projective model of the analytic quotient
in which CM points are algebraic. **This is a uniqueness criterion**;
existence and uniqueness in this definition, at levels including those of
the theorem, are outputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open AlgebraicGeometry CategoryTheory Analytic Exponential.Siegel
open scoped Matrix.Norms.Elementwise

abbrev Var := SFT (Sp qbar)
abbrev kemb := Sp.pt (algebraMap (↥qbar) ℂ)
abbrev pts (X : Var) : Type := X.pt kemb

def Arith {X : Var} (x : pts X) : Prop := IsClosed {x.1.support}

variable {g : ℕ}

scoped instance matPlots : Plots (Mat g) :=
  inferInstanceAs (Plots (Fin g → Fin g → ℂ))

-- Same definition via elementwise normed topology (Matrix topology diamond
-- at instance transparency). Enables use of `holAt_of_analyticAt`.
abbrev modelPlotsType (E : Type) [NormedAddCommGroup E] := Plots E

scoped instance matPlots' : modelPlotsType (Mat g) := matPlots

scoped instance matIsHolModel : IsHolModel (Mat g) :=
  inferInstanceAs (IsHolModel (Fin g → Fin g → ℂ))

abbrev Dom (D : Loc g) := ↥(loc D)
abbrev Level (D : Loc g) := Subgroup (Equiv.Perm (Dom D))

/-- Connected canonical model over k, with uniformization. -/
structure Model (D : Loc g) (Γ : Level D) (S : Var) (u : Dom D → pts S) : Prop where
  qp : IsQuasiProjective S.π
  smooth : Smooth S.π
  surj : Function.Surjective u
  iso (τ : Dom D) : HolIsoAt u τ
  orbit (τ z : Dom D) : u τ = u z ↔ ∃ γ ∈ Γ, γ τ = z
  special (τ : Dom D) : IsCMPoint τ.1 → Arith (u τ)
