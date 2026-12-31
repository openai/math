module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeSplit
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal

/-! Meal iso for a cube or banner -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


open Cuisine

variable [Serre.Available.{0}]
variable (d : Bool) (L : Lamps M) {U : UFrame I} {A B : Finset ℕ} {p s x : Batch M.N}

theorem cube_iso {v : Grain M.N}
    (solo : M.SoloSlot U) (h : Disjoint A B)
    (hp : p.Stays U A) (hq : (stack s v.box x).Stays U B) :
    (mealMap U L (cube d p s v x)).IsIso := by
  apply mealMap_isIso_of_annual
  filter_upwards [solo, hp, hq] with i a b c
  exact (L i).eye.view.map_isIso (cube_fire_iso d a h b c)

theorem banner_iso {v : Batch M.N}
    (solo : M.SoloSlot U) (h : Disjoint A B)
    (hp : p.Stays U A) (hq : (stack s v x).Stays U B) :
    (mealMap U L (banner d p s v x)).IsIso := by
  apply mealMap_isIso_of_annual
  filter_upwards [solo, hp, hq] with i a b c
  exact (L i).eye.view.map_isIso (banner_fire_iso d a h b c)
