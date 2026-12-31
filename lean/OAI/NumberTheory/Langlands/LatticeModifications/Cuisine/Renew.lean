module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.LatticeModifications.ButtonsSunray
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare

/-!
# Renewal license for a recipe

This concerns preservation and cubical exactness on the wide chamber
for the recipe (no extra horizontal fee). A given recipe may possess this
property for several route choices: on the whole palette, or for movement
in a single slot.

Bids are much weaker: there are cofinally many good flights and we only
ask to test at one pin per flight, in one placement per pose and charge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply

variable {I : Type} {M : Machine I}

/-- Bare route, on any ray. -/
def dry (s : Station I) (v : Viewer M) : Route M :=
  route s (bareOffice s.F v) (bareHead s.F)
    (fun y g => s.F.Sunray y ∧ g = 0) (fun _ => 0)

variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

def Recipe.Lasts (s : Station I) (v : Viewer M) (r : Recipe s.U v.lamp Z)
    (wide : Qty → Prop) (u : Route M) :=
  ∀ m, (r.wage wide).Renews s v u m

def Wage.Bids (s : Station I) (v : Viewer M) (w : Wage s.U v.lamp Z) (r : Route M) :=
  Abundance s.U r (fun y g _ φ => ∃ m, w.Test s v y g φ m)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
