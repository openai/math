module

public import OAI.NumberTheory.Langlands.OC.Stamp
public import OAI.NumberTheory.Langlands.Place.Map
import OAI.NumberTheory.Langlands.OC.Mat.BudgetMap

/-!
Compatibility of local ordinary matrices under change of field

We do not require ambient extra hypotheses. Every map on windows
intertwines, in particular on sector restriction. For the sector
splitting take the canonical partOut/partIn (`../ArithmeticIntersections/Arith/Place/Groups`):
they are tensor with the map on windows by definition.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Mat

variable {s : Scale} {F E : LField} {v : Place F} {w : Place E}
  {X Y : Space s} {M : Mat X Y v.Comp}
  (f : F →+* E) (hw : w.restrict f = v)

theorem AtMost.mapPlace {c} (h : M.AtMost c) :
    (M.map (Place.map f hw)).AtMost c := by
  intro r hr
  filter_upwards [h r hr] with i hi y x
  exact (Place.norm_map f hw _).le.trans (hi y x)

theorem mapPlace_sub_atPlace (M : Mat X Y v.Comp) (N : Mat X Y F) :
    M.map (Place.map f hw) - (N.map f).atPlace w =
    (M - N.atPlace v).map (Place.map f hw) := by
  ext i y x
  change Place.map f hw _ - algebraMap _ _ (f _) =
    Place.map f hw (_ - algebraMap F v.Comp (N i y x))
  rw [map_sub, Place.map_algebraMap]

end Mat

namespace Realization

variable {s : Scale} {B : Base} (r : Realization s B)
  {F : LField} {v : Place F} (X Y : Wire s)
  {M : Mat X.space Y.space v.Comp} {a b : ℝ}
  {E : LField} {w : Place E}
variable [PathAPI] [WinAPI] [AdeleBoxBound]

local notation "q" => B.place F v
local notation "t" => B.place E w

/-- Intertwining after change of field, both directions. -/
theorem win_field (g : X.space.grade = Y.space.grade)
    (hm : M.AtMost 0) (h : F ≤ E) (hw : w.restrict (LField.incl h) = v) {c d} :
    let f := r.win v a b X Y M
    let f' := r.win w c d X Y (M.map (Place.map _ hw))
    (∀ p : Mor ((q).window a b) ((t).window c d),
      f ≫ₐ (r.obj Y).obj ◁ₐ p = (r.obj X).obj ◁ₐ p ≫ₐ f') ∧
    (∀ p : Mor ((t).window c d) ((q).window a b),
      f' ≫ₐ (r.obj Y).obj ◁ₐ p = (r.obj X).obj ◁ₐ p ≫ₐ f) := by
  obtain ⟨N,hN,e⟩ := Mat.fine_approx g hm (min (-Arith.width a b) (-Arith.width c d))
  have left := r.stamp X Y hm hN (e.mono (min_le_left ..))
  have right := r.stamp X Y (a := c) (b := d)
    (hm.mapPlace _ hw) (hN.map (LField.incl h)) (by
      rw [Mat.mapPlace_sub_atPlace]
      exact (e.mapPlace _ hw).mono (min_le_right ..))
  rw [r.full.incl h hN] at right
  exact ⟨left.bridge right, right.bridge left⟩

end Realization
end OAI.NumberTheory.Langlands.OC
