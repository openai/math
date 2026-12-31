module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Avenue
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Contest

/-! # The game API -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]

variable (T : Table g f U) (e : Spool f U)

abbrev X := Bare e T.F T.recd T.c T.R.Wide
abbrev Y := Bare e T.G T.recd T.c T.L.Wide
abbrev XP (p : T.Pulse) :=
  Paid e T.F T.recd T.c p.k T.a (Cuisine.Aim T.R.Wide T.R T.a)
abbrev YP (p : T.Pulse) :=
  Paid e T.G T.recd T.c p.k T.a (Cuisine.Aim T.L.Wide T.L T.a)

variable {e} {p : T.Pulse}

abbrev pair (x : T.X e) (y : T.Y e) : Deal y.hall x.hall (Worth.Mask S) :=
  auction (a := y.scope) (b := x.scope) T.recipe (fun r _ _ => T.fee r)
    y.mount y.lens y.isOpen x.mount x.lens x.isOpen

abbrev pairX (x : T.XP e p) (y : T.Y e) : Deal y.hall x.hall (Worth.Mask S) :=
  auction (a := y.scope) (b := x.scope) T.recipe (fun r _ z => T.price p r z)
    y.mount y.lens y.isOpen x.mount x.lens x.isOpen

abbrev pairY (x : T.X e) (y : T.YP e p) : Deal y.hall x.hall (Worth.Mask S) :=
  auction (a := y.scope) (b := x.scope) T.recipe (fun r z _ => T.price p r z)
    y.mount y.lens y.isOpen x.mount x.lens x.isOpen

abbrev game (u : T.XP e p) (y : T.Y e) (ψ : y.hall.cat → ℝ) (a : ℝ)
    (symbol : MvPolynomial (Option T.F) ℂ) :
    Game u.hall y.hall (Worth.Mask S) (Option T.F) where
  d := T.pairX u y
  ψ := ψ
  χ := u.O.venue.P.χ
  i := none
  axis | none => 1 | some _ => 0
  m := T.m
  a := a
  symbol := symbol

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table
