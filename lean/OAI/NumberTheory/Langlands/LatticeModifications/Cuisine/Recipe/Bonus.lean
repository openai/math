module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Avenue
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Portion

/-!
# Bonus wage

Joint station. Choose an axis bay and a portion for each fee,
intended first on the axis alone. Peel to the whole station.
Read this wage both by the paid-axis XP route (wet) and the
other axis (dry).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Tide

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
variable {U : UFrame I} {l : Lamps M} {Z : Type} {F : Face}

def Recipe.bonus (r : Recipe U l Z) (wide : Qty → Prop)
    (p : Bay F) (a : ℚ) (cuts : ℚ → Portion U l) : Wage U l Z where
  recipe := r
  pose := Aim wide p a
  credit := some (fun x b => (cuts b).peel (lane p) x)

lemma Recipe.bonus_cut (r : Recipe U l Z) (wide : Qty → Prop)
    (p : Bay F) (a : ℚ) (cuts : ℚ → Portion U l) (x : Qty) (b : ℚ) :
    (r.bonus wide p a cuts).cut x b = (cuts b).peel (lane p) x := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
