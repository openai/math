module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Diagram

/-!
# Binder macros for geometry algorithms

Common patterns for the effectiveness proof. Each expands to ALL binders
for a type/object and its metadata as indicated, followed by an arrow for
the corresponding input data. Multiple identifiers e.g. `ESCH R X Y`
bind one at a time left-to-right (`ESCH R X, ESCH R Y`); avoid capture
of variables in parameters such as `R`.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

open AlgebraicGeometry CategoryTheory

/-- Enumerable noetherian commutative ring; `eff_intro R _ _ _ _`. -/
scoped macro "ERING " Rs:ident+ ", " t:term : term => do
  Rs.foldrM (init := t) fun R t =>
    `(ALL ($R:ident : Type) [CommRing $R] [IsNoetherianRing $R] [ERep $R],
        enumRing $R ⟶ₑ $t)

/-- Enumerable field; `eff_intro K _ _ _`. -/
scoped macro "EFIELD " Ks:ident+ ", " t:term : term => do
  Ks.foldrM (init := t) fun K t =>
    `(ALL ($K:ident : Type) [Field $K] [ERep $K], enumField $K ⟶ₑ $t)

/-- Finite type (`[Finite]`, not Fintype); `eff_intro ι _ _ _`. -/
scoped macro "EFIN " ιs:ident+ ", " t:term : term => do
  ιs.foldrM (init := t) fun ι t =>
    `(ALL ($ι:ident : Type) [Finite $ι] [ERep $ι], finData $ι ⟶ₑ $t)

/-- Scheme(s) over R; `eff_intro X _ _`. -/
scoped macro "ESCH " R:term:max Xs:(ppSpace ident)+ ", " t:term : term => do
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : SchFT $R) [AGFrame $X], schemeData $X ⟶ₑ $t)

/-- Small category with finite data (no FinCategory assumption);
`eff_intro J _ _ _ _`. -/
scoped macro "ECAT " Js:ident+ ", " t:term : term => do
  Js.foldrM (init := t) fun J t =>
    `(ALL ($J:ident : Type) [SmallCategory $J]
          [ERep $J] [∀ i j : $J, ERep (i ⟶ j)],
        finCatData $J ⟶ₑ $t)

/-- Diagram(s) of schemes over R; `eff_intro F _ _`. -/
scoped macro "EDIAG " J:term:max ppSpace R:term:max Fs:(ppSpace ident)+ ", " t:term : term => do
  Fs.foldrM (init := t) fun F t =>
    `(ALL ($F:ident : $J ⥤ SchFT $R) [∀ i, AGFrame (Functor.obj $F i)],
        diagramData $F ⟶ₑ $t)

end OAI.NumberTheory.Transcendence.Effective
