module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiData
public import OAI.NumberTheory.Transcendence.Geo.SA.EffMapDefs
public import OAI.NumberTheory.Transcendence.Lefschetz.HS
public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-! # Computing actual Betti cohomology

The core algorithmic assertions (`BettiCompute`). See `BettiDefs`
for representation of Betti cohomology.

Given a semialgebraic presentation of a space or cell:

* integral: compute as a finitely generated abelian group.
* over a field (e.g. ℚ): finite-dimensional vector space, effective
  basis.
* finite coefficients: finite group, give the whole list.
-/

public section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective
open Betti

local macro "FIELD " K:ident ", " t:term : term =>
  `(ALL ($K:ident : Type) [Field $K] [ERep $K], enumField $K ⟶ₑ $t)

local macro "FINITE " B:ident ", " t:term : term =>
  `(ALL ($B:ident : Type) [AddCommGroup $B] [ERep $B],
      finData $B ⟶ₑ addGroupOps $B ⟶ₑ $t)

/-- Cell(s) with semialgebraic presentation (use this macro instead
of `ESACELL`, which can have inference issues).
`ESING C F A B` binds one at a time (avoid capture in C and F). -/
scoped macro "ESING " C:term:max ppSpace F:term:max As:(ppSpace ident)+ ", " t:term : term =>
  do As.foldrM (init := t) fun A t =>
    `(ALL ($A:ident : Cell $C) [ERep (Cell.ι $A)]
          [∀ i, Geo.SACoord (Functor.obj $F (Cell.X $A i) : TopCat.{0})]
          [∀ i, SACode (Functor.obj $F (Cell.X $A i) : TopCat.{0})],
        cellSAData $A $F ⟶ₑ $t)

local macro "CEL " F:ident ppSpace A:ident ", " t:term : term =>
  `(ALL (C : Type 1) [Category.{0} C] ($F:ident : C ⥤ TopCat.{0}),
      ESING C $F $A, $t)


class BettiCompute : Prop where
  int_space : Can (ESPACE X, INPUT i, abData (cohom ℤ X i))
  field_space : Can (ESPACE X, FIELD K, INPUT i,
    vectorData K (cohom K X i) ∧ₑ enumerate (cohom K X i))
  finite_space : Can (ESPACE X, FINITE B, INPUT i, finData (cohom B X i))

  int_cell : Can (CEL F A, INPUT i, abData (A.HS F ℤ i))
  field_cell : Can (CEL F A, FIELD K, INPUT i,
    vectorData K (A.HS F K i) ∧ₑ enumerate (A.HS F K i))
  finite_cell : Can (CEL F A, FINITE B, INPUT i, finData (A.HS F B i))

namespace BettiCompute
attribute [effect 1100] int_space int_cell
attribute [effect 1090] field_space field_cell
attribute [effect] finite_space finite_cell
end BettiCompute
