module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-!
# Receipt: a yearly prescription on an enlarged deck

This authenticates literal grain equations on that deck and every
usage below it (by sticking to the same pages and labels).
See field `year` (`Rewound`) for the equations
and yearly exactness on the gear of the costumed actor and its wires.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open scoped Ac
open Supply Vacuum Filter Costume Dust Needle Soot

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {I : Type} {U : UFrame I} {T : Theme I}
  {x : Yearly E T} {v : ∀ i, (x i).View}
  {A : T.Patch} {m n : T.Records} {d D : Deck U}

abbrev Roll (x : Yearly E T) (n : T.Records) := ∀ i, Repair ((x i).chart (n i))

/-- New pages; same ordinary words (badge book) and actors. -/
abbrev Roll.pages (R : Roll x n) := fun i => (R i).weave

abbrev Ribbon (K : Ac.{0}) := ℕ+ → K

def Correct (E : Costumer K) (L : Ribbon K) : Prop :=
  ∀ b : ℕ+, (b : ℕ) * E.rank (L b) = 1

abbrev Arity := Badges → ℕ+

abbrev Bands := Badges → Prop

def vintage (old : Bands) (B : Badges) : Finset Badges :=
  by classical exact B.powerset.filter old

/-- Roles chosen to support sharp literal meanings. -/
structure Tall {s : Script} (y : Costume E s) (v : y.View) : Prop extends y.Ready where
  shop : Shop (y.eye v) y.wire E.rank
  sharp (a : s.Record) : a.Sound → (y.weave a).Sharp (y.eye v).toll a.tray.badges

/-- Certificate for the equations in every word used at subdecks.
`old` nominates legacy emissions (otherwise can be new even if arity is one).
`L` specifies ribbons for the others.
Everything a.e. across the years as usual. -/
structure Receipt (d D : Deck U) (A : T.Patch) (m n : T.Records)
    (x : Yearly E T) (v : ∀ i, (x i).View)
    (ar : Arity) (old : Bands) (L : Ribbon K) (R : Roll x n) : Prop extends
    Board d D A m n where
  on : E.On
  equipped : (x.years v).Equipped U (x.buttons v)
  tall i : Tall (x i) (v i)
  correct : Correct E L
  year : ∀ᶠ i in U.f, Rewound ((x i).eye (v i)) E.rank (D.tray i).badges ar
    (vintage old (D.tray i).badges) L (R i)

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
