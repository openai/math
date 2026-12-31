module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sections
public import Mathlib.CategoryTheory.Limits.Final.Type

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


universe v u v₂ u₂ i w

/-!
# Sections via a row chart

Evaluation on the chart is injective on sections if all objects map to the chart.
It maps onto invariants if chart lifts are connected by row steps.
A functor preserving a chart and its row arrows is final, so preserves global
sections of all presheaves by pullback.
-/

variable {C : Type u} [Category.{v} C] {X : C} {ι : Type i}
variable {row : ι → (X ⟶ X)}

/-- Lifts into a chart are related if connected by a zigzag of row steps. -/
abbrev RelatedLifts (row : ι → (X ⟶ X)) {Y : C} : (Y ⟶ X) → (Y ⟶ X) → Prop :=
  Relation.EqvGen (fun f g => ∃ i, g = f ≫ row i)

/-- Criterion for a chart to present the terminal object by row invariance. -/
structure RowChart (row : ι → (X ⟶ X)) : Prop where
  reaches (Y : C) : Nonempty (Y ⟶ X)
  connected {Y : C} (f g : Y ⟶ X) : RelatedLifts row f g

/-- Descent problem for a section on a chart. -/
def Descends (P : Cᵒᵖ ⥤ Type w) (x : SAt P X) : Prop :=
  ∃ s : P.sections, gsec s X = x

variable {P : Cᵒᵖ ⥤ Type w}

theorem gsec_injective (h : ∀ Y, Nonempty (Y ⟶ X)) :
    Function.Injective (fun s : P.sections => gsec s X) := by
  intro s t (e : gsec s X = _)
  refine ext_gsec fun Y => ?_
  obtain ⟨f⟩ := h Y
  rw [← rsec_gsec s f, ← rsec_gsec t f, e]

theorem Descends.equal {x : SAt P X} (hx : Descends P x)
    {Y : C} (f g : Y ⟶ X) : rsec P f x = rsec P g x := by
  obtain ⟨s, rfl⟩ := hx
  simp

theorem Descends.invariant {x : SAt P X} (hx : Descends P x)
    (f : X ⟶ X) : rsec P f x = x := by
  obtain ⟨s, rfl⟩ := hx
  simp

theorem descends_of_equal (h : ∀ Y, Nonempty (Y ⟶ X)) {x : SAt P X}
    (heq : ∀ ⦃Y⦄ (f g : Y ⟶ X), rsec P f x = rsec P g x) :
    Descends P x := by
  let f (Y : C) := (h Y).some
  refine ⟨mkGsec (fun Y => rsec P (f Y) x) ?_, ?_⟩
  · intro Y Z g
    rw [← rsec_comp]
    apply heq
  · exact (heq _ (𝟙 X)).trans (rsec_id ..)

theorem RelatedLifts.equal {x : SAt P X} {Y : C} {f g : Y ⟶ X}
    (h : RelatedLifts row f g) (hx : ∀ i, rsec P (row i) x = x) :
    rsec P f x = rsec P g x := by
  induction h with
  | rel _ _ h =>
    obtain ⟨i, rfl⟩ := h
    rw [rsec_comp, hx]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

namespace RowChart
variable (H : RowChart row)
include H

theorem injective : Function.Injective (fun s : P.sections => gsec s X) :=
  gsec_injective H.reaches

theorem descends_iff {x : SAt P X} :
    Descends P x ↔ ∀ i, rsec P (row i) x = x :=
  ⟨fun hx _ => hx.invariant _, fun hx =>
    descends_of_equal H.reaches fun _ f g => (H.connected f g).equal hx⟩

variable {D : Type u₂} [Category.{v₂} D] (F : D ⥤ C)

/-- A map preserving a chart is final. (We don't need the connectedness of the chart
in the source.) -/
theorem final {S : D} (iso : F.obj S ≅ X)
    (hrow : ∀ i, ∃ a : S ⟶ S, F.map a ≫ iso.hom = iso.hom ≫ row i)
    (hr : ∀ T, Nonempty (T ⟶ S)) : F.Final := by
  constructor
  intro Y
  let vertex (f : Y ⟶ X) : StructuredArrow Y F := .mk (f ≫ iso.inv)
  have zig (f g : Y ⟶ X) : Zigzag (vertex f) (vertex g) := by
    induction H.connected f g with
    | rel f g h =>
      obtain ⟨i, rfl⟩ := h
      obtain ⟨a, e⟩ := hrow i
      refine .of_hom (StructuredArrow.homMk a ?_)
      change (f ≫ iso.inv) ≫ F.map a = (f ≫ row i) ≫ iso.inv
      apply (cancel_mono iso.hom).mp
      simp [e]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  obtain ⟨f⟩ := H.reaches Y
  have : Nonempty (StructuredArrow Y F) := ⟨vertex f⟩
  have fan (A : StructuredArrow Y F) : Zigzag A (vertex f) := by
    obtain ⟨a⟩ := hr A.right
    refine (Zigzag.of_hom ?_).trans (zig (A.hom ≫ F.map a ≫ iso.hom) _)
    refine StructuredArrow.homMk a ?_
    change A.hom ≫ F.map a = (A.hom ≫ F.map a ≫ iso.hom) ≫ iso.inv
    simp
  exact zigzag_isConnected fun A B => (fan A).trans (fan B).symm

end RowChart
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
