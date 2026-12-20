module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction

open Arith.Local

variable (p : ℕ) [Fact p.Prime]

/-- Ring of integers in the algebraic closure of ℚ_p. -/
abbrev O : Type := integers (Qpbar p)

/-- The residue field. -/
abbrev FF : Type := res (Qpbar p)

abbrev generic : Sp (Qpbar p) ⟶ Sp (O p) := Sp.map (algebraMap (O p) (Qpbar p))
abbrev closed : Sp (FF p) ⟶ Sp (O p) := Sp.map (IsLocalRing.residue (O p))

variable {p}

/-- A projective abelian scheme model exists. -/
def Potential (A : AGp (Sp (Qpbar p))) : Prop :=
  ∃ M : AGp (Sp (O p)), M.AbVar ∧ Nonempty (AGp.Cart (generic p) A M)

/-- Abelian variety with (potentially) good reduction at `ι`. -/
def PotentialGood (ι : qbar →+* Qpbar p) (A : AGp (Sp qbar)) : Prop :=
  A.AbVar ∧ Potential (A.baseChange (Sp.map ι))

end OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction
