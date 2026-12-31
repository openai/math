module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Dawn

/-!
# Bounty

A weakened bare renewal policy, e.g. at ground: not demanding renewal
on all eligible flights, just on a uniform ample supply. Per axis.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

def Wage.Bounty (s : Station I) (v : Viewer M) (w : Wage s.U v.lamp Z) (t : Station I) :=
  Abundance s.U (dry t v) (fun y g _ φ => φ.Bright s ∧ ∀ m, w.License s v y g φ m)

def Recipe.Bountiful (s : Station I) (v : Viewer M) (r : Recipe s.U v.lamp Z)
    (wide : Qty → Prop) (t : Station I) :=
  (r.wage wide).Bounty s v t

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
