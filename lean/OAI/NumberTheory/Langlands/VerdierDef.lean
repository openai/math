module

public import OAI.NumberTheory.Langlands.DG.Underlying

/-!
# Verdier localization interface

For stable dg categories, by a thick subcategory. This file only
specifies the properties used (universal property for small
targets + calculus of fractions); for the construction and stronger
properties see separate work.
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits

universe u v

/-- Localization properties at ordinary categorical level. In addition
to kernel and essential surjectivity we specify fraction properties
in both directions. -/
structure Fractions {A : Type u} {B : Type v} [Category* A] [Category* B]
    (neg : A → Prop) (F : A ⥤ B) : Prop where
  essSurj : F.EssSurj
  isZero_iff ⦃X⦄ : IsZero (F.obj X) ↔ neg X
  roof ⦃X Y⦄ (f : F.obj X ⟶ F.obj Y) :
    ∃ (Z : A) (s : Z ⟶ X) (g : Z ⟶ Y), IsIso (F.map s) ∧ F.map s ≫ f = F.map g
  cospan ⦃X Y⦄ (f : F.obj X ⟶ F.obj Y) :
    ∃ (Z : A) (t : Y ⟶ Z) (g : X ⟶ Z), IsIso (F.map t) ∧ f ≫ F.map t = F.map g
  cancel_src ⦃X Y⦄ ⦃f g : X ⟶ Y⦄ : F.map f = F.map g →
    ∃ (Z : A) (s : Z ⟶ X), IsIso (F.map s) ∧ s ≫ f = s ≫ g
  cancel_tgt ⦃X Y⦄ ⦃f g : X ⟶ Y⦄ : F.map f = F.map g →
    ∃ (Z : A) (t : Y ⟶ Z), IsIso (F.map t) ∧ f ≫ t = g ≫ t

namespace DG

/-- Verdier quotient: universal property for maps to small stable
dg categories, and fractions on the underlying functor. -/
structure IsVerdier {C D : DGCat.{0}} (neg : C.Obj → Prop) (F : Enh C D) : Prop
    extends Fractions neg F.h where
  full (T : DGCat.{0}) [Stable T] : (F.pre T).h.Full
  faithful (T : DGCat.{0}) [Stable T] : (F.pre T).h.Faithful
  desc ⦃T : DGCat.{0}⦄ [Stable T] (G : Enh C T) :
    (∀ X, neg X → IsZero (G.ob X)) →
    ∃ H : Enh D T, Nonempty (H.comp F ≅ G)

end DG
end OAI.NumberTheory.Langlands
