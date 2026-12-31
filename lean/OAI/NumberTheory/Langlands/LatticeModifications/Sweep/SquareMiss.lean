module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Cable

/-!
# Missed ranks through squares
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open _root_.CategoryTheory

variable {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
  {W : TriCat.{0}}

lemma IsoArrow.map {a b c d : C} {f : a ⟶ b} {g : c ⟶ d}
    (h : IsoArrow f g) (F : C ⥤ D) : IsoArrow (F.map f) (F.map g) := by
  obtain ⟨i,j,sq⟩ := h
  exact ⟨F.mapIso i, F.mapIso j, by simpa using congrArg F.map sq⟩

lemma IsoArrow.missed {a b c d : W} {f : a ⟶ b} {g : c ⟶ d}
    (h : IsoArrow f g) (Q : Price W) (p : ℝ) :
    miss Q p f = miss Q p g := by
  obtain ⟨_,_,sq⟩ := h
  exact (miss_square Q p sq).symm

lemma miss_nat (Q : Price W) (p : ℝ)
    {F G : C ⥤ W} (i : F ≅ G) {a b : C} (f : a ⟶ b) :
    miss Q p (F.map f) = miss Q p (G.map f) :=
  (miss_square _ _ (i.hom.naturality f)).symm


lemma miss_nat₁ (Q : Price W) (p : ℝ)
    {F : C ⥤ D} {G : D ⥤ W} {K : C ⥤ W}
    (i : F ⋙ G ≅ K) {a b : C} (f : a ⟶ b) :
    miss Q p (G.map (F.map f)) = miss Q p (K.map f) :=
  miss_nat Q p i f

lemma miss_nat₂ (Q : Price W) (p : ℝ)
    {F : C ⥤ D} {G : D ⥤ W} {K : C ⥤ E} {L : E ⥤ W}
    (i : F ⋙ G ≅ K ⋙ L) {a b : C} (f : a ⟶ b) :
    miss Q p (G.map (F.map f)) = miss Q p (L.map (K.map f)) :=
  miss_nat Q p i f

lemma Berth.Hears.missed {d : ℕ} {X : Berth} {s : Sonar d X.dial}
    (h : X.Hears s) (p : ℝ) (y : ℚ)
    {a b : X.slot.Act} (f : a ⟶ b) :
    miss X.slot.Q p ((X.slot.Γ y).map f) =
      miss s.base.P p ((s.hear y).h.map (X.enter.map f)) := by
  obtain ⟨F,disp,⟨i⟩⟩ := h y
  exact ((miss_nat₂ _ _ i f).trans (miss_display disp p _)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
