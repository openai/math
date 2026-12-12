module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS
import OAI.NumberTheory.Transcendence.Geo.Betti.CrossFlip

/-! # Commutativity of exterior product -/

public section
open CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.Cell

open BraidedCategory

lemma crossS_comm {C : Type*} [Category* C]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R]
    {X Y : Cell C} {i j k : ℤ} (h : i+j=k)
    (x : X.HS F R i) (y : Y.HS F R j) :
    crossS F R h x y =
      Cx.sign (i*j) • pullS F R k (β_ X Y).hom
        (crossS F R (by omega) y x) :=
  (Betti.cross_commUpTo (R := R) F).cell.H X Y h x y

end OAI.NumberTheory.Transcendence.Cell
