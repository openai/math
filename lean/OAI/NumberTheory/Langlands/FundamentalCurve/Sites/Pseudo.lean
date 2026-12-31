module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


universe v u

/-- Diagram of displays and base-preserving functors up to coherent isomorphism.
We use arrows with specified equalities, e.g. a compositor for any equality `f ≫ g = h`,
to avoid dependent casts in naturality and coherence, and in the Grothendieck construction. -/
structure Pseudo (k : Type) [CommRing k] (C : Type u) [Category.{v} C] where
  obj : C → Display k
  map {i j} (f : i ⟶ j) : DisplayMap (obj i) (obj j)
  unit {i} (X : (obj i).Test) : (map (𝟙 i)).obj X ⟶ X
  mult {i j l} (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h) (X : (obj i).Test) :
    (map h).obj X ⟶ (map g).obj ((map f).obj X)
  unit_base {i} (X : (obj i).Test) : baseMap (unit X) = 𝟙 X.base
  mult_base {i j l} (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h) (X : (obj i).Test) :
    baseMap (mult f g e X) = 𝟙 X.base
  unit_iso {i} (X : (obj i).Test) : IsIso (unit X)
  mult_iso {i j l} (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h) (X : (obj i).Test) :
    IsIso (mult f g e X)
  unit_nat {i} {X Y : (obj i).Test} (a : X ⟶ Y) :
    (map (𝟙 i)).map a ≫ unit Y = unit X ≫ a
  mult_nat {i j l} (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h)
    {X Y : (obj i).Test} (a : X ⟶ Y) :
    (map h).map a ≫ mult f g e Y = mult f g e X ≫ (map g).map ((map f).map a)
  unit_left {i j} (f : i ⟶ j) (X : (obj i).Test) :
    mult (𝟙 i) f (Category.id_comp f) X ≫ (map f).map (unit X) = 𝟙 _
  unit_right {i j} (f : i ⟶ j) (X : (obj i).Test) :
    mult f (𝟙 j) (Category.comp_id f) X ≫ unit _ = 𝟙 _
  assoc {i j l m} (f : i ⟶ j) (g : j ⟶ l) (h : l ⟶ m)
    {p q r} (ep : f ≫ g = p) (eqn : g ≫ h = q) (el : p ≫ h = r)
    (er : f ≫ q = r) (X : (obj i).Test) :
    mult p h el X ≫ (map h).map (mult f g ep X) =
      mult f q er X ≫ mult g h eqn _

attribute [instance] Pseudo.unit_iso Pseudo.mult_iso
attribute [simp] Pseudo.unit_base Pseudo.mult_base

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
