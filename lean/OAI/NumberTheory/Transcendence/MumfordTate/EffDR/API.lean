module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Rep
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Embeds
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiData
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellMore
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Binders

/-!
# Effective algebraic de Rham

Interfaces for operations on `HD` and their inputs by forms.
Fields with effective embedding into algebraic numbers; enumerable
with decidable equality. All tasks uniform (even in the field).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

open Cell

/-- Operations on global forms written as sums of words (also valid
for non-affines, though the representation there can be partial).
On affines can enumerate, semitest equality. -/
class EDRForms : Prop where
  ops : Can (ERING R, ESCH R X,
    cxOps ((NΓ R).obj (op X)) ∧ₑ (INPUT n, smulOps R (((NΓ R).obj (op X)).E n)))
  map : Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y, getE ((NΓ R).map f.op))
  aff : Can (ERING R, ESCH R X, ALL [IsAffine X.X], INPUT n,
    enumerate (((NΓ R).obj (op X)).E n) ∧ₑ semiEqE (((NΓ R).obj (op X)).E n))
  cellOps : Can (ERING R, ECELL R X,
    cxOps (X.coh (NΓ R)) ∧ₑ (INPUT n, smulOps R ((X.coh (NΓ R)).E n)))
  pull : Can (ERING R, ECELL R X Y, INPUT f : X ⟶ Y, getE (Cell.pull (NΓ R) f))

attribute [effect] EDRForms.ops EDRForms.map EDRForms.aff EDRForms.cellOps EDRForms.pull

/-- Basic operations; not requiring computation of period integrals. -/
class EDRSemi : Prop extends EDRForms where
  data : Can (EDRFIELD K, ECELL K X, INPUT i,
    moduleOps K (X.HD i) ∧ₑ enumerate (X.HD i) ∧ₑ semiEqE (X.HD i))
  fromForms : Can (EDRFIELD K, ECELL K X, INPUT i, getE (X.fromForms i))
  pullD : Can (EDRFIELD K, ECELL K X Y, INPUT (f : X ⟶ Y) (i : ℤ),
    getE (Cell.pullD i f))
  shift : Can (EDRFIELD K, ECELL K X, INPUT s j i : ℤ, ALL h : s+j=i,
    getE (X.shiftD h))

attribute [effect] EDRSemi.data EDRSemi.fromForms EDRSemi.pullD EDRSemi.shift

/-- Strong API: can decide equality, find bases too. -/
class EDR : Prop extends EDRSemi where
  vector : Can (EDRFIELD K, ECELL K X, INPUT i,
    vectorData K (X.HD i))

attribute [effect] EDR.vector

end OAI.NumberTheory.Transcendence.Effective
