module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey

import OAI.NumberTheory.Langlands.MapBar

/-! Single-square compatibility. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace LocMackey

open Langlands

private lemma single {I : Type*} {A : I → Type*} (p q : ∀ i, A i → Prop)
    (hp : ∀ i, ∃ x, p i x) (hq : ∀ x : ∀ i, A i, (∀ i, p i (x i)) → ∀ i, q i (x i))
    (i : I) (x : A i) (h : p i x) : q i x := by
  classical
  choose y hy using hp
  have := hq (Function.update y i x) (by
    intro j
    by_cases e : j = i
    · cases e; simpa
    · simpa [e] using hy j) i
  simpa using this

variable {K ι} [HasLoc K] [LocMackey K]
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}

theorem square_fin (a : MotionArc K ι ι') {v : FinPlace F} {w : FinPlace E}
    (hw : w.restrict a.f.base = v)
    (l : ClosureHom v.Comp w.Comp) (hc : Continuous l.base)
    (h : ∀ x, l.base (algebraMap F _ x) = algebraMap E _ (a.f.base x)) :
    ∃ r, ∀ y, locFin K ι v (LocalWeil.map l hc y.1, y.2) * r =
      r * a.map (locFin K ι' w y) := by
  let I := {w : FinPlace E // w.restrict a.f.base = v}
  refine single (A := fun i : I ↦ ClosureHom v.Comp i.val.Comp)
    (fun _ l ↦ Continuous l.base ∧ ∀ x, l.base (algebraMap F _ x) = algebraMap E _ (a.f.base x))
    (fun i l ↦ ∀ hc, ∃ r, ∀ y, locFin K ι v (LocalWeil.map l hc y.1, y.2) * r =
      r * a.map (locFin K ι' i.val y))
    ?_ ?_ ⟨w, hw⟩ l ⟨hc, h⟩ hc
  · intro i
    exact ⟨Place.mapBar _ (congrArg Place.finite i.2),
      (Place.mapBar_isometry _ _).continuous, Place.map_algebraMap _ _⟩
  · intro l h i _
    obtain ⟨r, hr⟩ := fin a v Subtype.val Subtype.val_injective (by simp) l
      (fun i ↦ (h i).1) (fun i ↦ (h i).2)
    exact ⟨r i, hr.comm i⟩

theorem square_inf (a : MotionArc K ι ι') {v : InfinitePlace F} {w : InfinitePlace E}
    (hw : w.comap a.f.base = v)
    (l : ClosureHom v.Comp w.Comp) (hc : Continuous l.base)
    (h : ∀ x, l.base (algebraMap F _ x) = algebraMap E _ (a.f.base x)) :
    ∃ r, ∀ y, locInf K ι v (LocalWeil.map l hc y) * r =
      r * a.map (locInf K ι' w y) := by
  let I := {w : InfinitePlace E // w.comap a.f.base = v}
  refine single (A := fun i : I ↦ ClosureHom v.Comp i.val.Comp)
    (fun _ l ↦ Continuous l.base ∧ ∀ x, l.base (algebraMap F _ x) = algebraMap E _ (a.f.base x))
    (fun i l ↦ ∀ hc, ∃ r, ∀ y, locInf K ι v (LocalWeil.map l hc y) * r =
      r * a.map (locInf K ι' i.val y))
    ?_ ?_ ⟨w, hw⟩ l ⟨hc, h⟩ hc
  · intro i
    exact ⟨Place.mapBar _ (congrArg Place.infinite i.2),
      (Place.mapBar_isometry _ _).continuous, Place.map_algebraMap _ _⟩
  · intro l h i _
    obtain ⟨r, hr⟩ := LocMackey.inf a v Subtype.val Subtype.val_injective (by simp) l
      (fun i ↦ (h i).1) (fun i ↦ (h i).2)
    exact ⟨r i, hr.comm i⟩

end LocMackey
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
