module

public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Furnace
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Toll

/-!
# Costume: dressing a station-year

A `Costumer` is common global wire data. A `Costume`, for a preparation script,
equips a bench with actions, views, and charts against this background.
This is raw data for **one year**; in usage it may vary arbitrarily between
years. Its chart **of the record** is used to dress all multiplier systems.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Supply Dust

/-- Common costuming data. -/
structure Costumer (K : Ac.{0}) [Tensor K] where
  rank : K → ℝ
  src (X : K) : Spigot X
  mill (T : Tray) : Mill K Badge
  aux : ℝ → K

variable {K : Ac.{0}} [Tensor K]

structure Costumer.On (E : Costumer K) : Prop where
  rank : Spigot.IsRank E.rank
  unit : E.rank (tUnit K) = 1
  rotor (X) : (E.src X).Rotor E.rank
  aux {r} : 0 ≤ r → E.rank (E.aux r) = r
  mill {T : Tray} : T.Names → (E.mill T).Lit T.badges E.rank
  agrees {T T' : Tray} :
    T'.Names → T ⊆ T' → Mill.Agrees T.badges (E.mill T) (E.mill T')


/-- For a station year. -/
structure Costume (E : Costumer K) (S : Script) where
  a : Armor
  wire : TFun K a.B.N
  seed : a.B.S.Region
  test : a.B.S.Region
  chart (r : S.Record) : Dust.Chart (E.mill r.tray) wire

namespace Costume

variable {E : Costumer K} {S : Script} (x : Costume E S)

/-- A family across years with varying background scripts. -/
abbrev Yearly (E : Costumer K) {I : Type} (T : Theme I) := ∀ i, Costume E (T i)

abbrev B := x.a.B
abbrev View := x.a.View
abbrev socket (v : x.View) := x.a.socket v
abbrev eye (v : x.View) := x.a.eye v

def stampAux (q : ℚ) := x.wire (E.aux q)

def seedRoles : Set ℕ := {n | n % 4 = 0}
def testRoles : Set ℕ := {n | n % 4 = 1}

abbrev weave (r : S.Record) := (x.chart r).weave
def book (r : S.Record) := r.tray.weaveBook (x.weave r)

/-- The raw bench and storage are available year-round (even off any regime
where the preparation works). -/
structure Staffed : Prop where
  rank (X) : x.B.rank (x.wire X) = E.rank X
  seeds : x.B.S.Bank x.seed
  tests : x.B.S.Bank x.test
  separate : Disjoint x.seed x.test
  room : x.B.S.Bank (x.seed ⊔ x.test)ᶜ
  supply : Spigot.Supply x.B.rank

theorem Staffed.aux {x : Costume E S} (e : E.On) (h : x.Staffed)
    {q : ℚ} (p : 0 ≤ q) : x.B.rank (x.stampAux q) = q :=
  (h.rank _).trans (e.aux (by exact_mod_cast p))

end Costume
end OAI.NumberTheory.Langlands.LatticeModifications
