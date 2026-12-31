module
import OAI.NumberTheory.Langlands.DG.Control

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pane
public import OAI.NumberTheory.Langlands.Probe.Addenda
public import OAI.NumberTheory.Langlands.DG.Stem.Bay.SpanFF

/-!
# Maps tested at the top
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pane

open _root_.CategoryTheory DG


open Probe SubLine

variable {ι : Type} {s t : Set (ι → ℚ)} {d : ι → ℕ}
variable {A B : DGCat.{0}} {J : Enh A B}

/-- Object extending globally. -/
def Global (X : (SubLine.cat d s B).Obj) :=
  ∃ Y, Nonempty ((restrict d s B).obj Y ≅ X)

lemma global_view (s : Set (ι → ℚ)) (J : Enh A B) (X : (Probe.cat ℚ d A).Obj) :
    Global ((view d s J).obj X) :=
  ⟨_, ⟨Iso.refl _⟩⟩

lemma Global.iso {X Y : (SubLine.cat d s B).Obj} (x : Global X) (e : X ≅ Y) :
    Global Y := by
  obtain ⟨Z,⟨i⟩⟩ := x; exact ⟨Z,⟨i ≪≫ e⟩⟩

lemma Global.trim (h : s ⊆ t) {X : (SubLine.cat d t B).Obj} (x : Global X) :
    Global ((SubLine.trim d h B).h.obj X) := by
  obtain ⟨Z,⟨i⟩⟩ := x
  refine ⟨Z,?_⟩
  rw [← trim_restrict d h]
  exact ⟨(SubLine.trim d h B).h.mapIso i⟩

def Summit (s t : Set (ι → ℚ)) : Prop :=
  ∃ x y, (∀ i, x i < y i) ∧ Set.Icc x y ⊆ s ∧ t ⊆ Set.Iic y

private lemma postIso {C D : Type} [Category.{0} C] [Category.{0} D] (F : C ⥤ D)
    {X Y Z} (i : Y ≅ Z)
    (u : Function.Bijective (F.map (X := X) (Y := Y))) :
    Function.Bijective (F.map (X := X) (Y := Z)) := by
  constructor
  · intro f g eq
    apply (cancel_mono i.inv).mp
    apply u.1
    rw [Functor.map_comp, Functor.map_comp, eq]
  · intro f
    obtain ⟨g,e⟩ := u.2 (f ≫ F.map i.inv)
    refine ⟨g ≫ i.hom, ?_⟩
    rw [F.map_comp,e,Category.assoc,← F.map_comp,i.inv_hom_id,F.map_id,Category.comp_id]

private lemma pullNoNeg (C D : DGCat.{0}) [Stable C] [Stable D]
    (F : Strict C D) {X Y} (h : ∀ k, Function.Injective
      (F.h.map (X := X) (Y := C.triCat.shift Y k)))
    (n : D.NoNeg (F.obj X) (F.obj Y)) : C.NoNeg X Y := by
  rw [DGCat.noNeg_shift] at n ⊢
  intro k l
  constructor
  intro f g
  apply h
  exact (cancel_mono (F.exact.shift Y k).some.hom).mp (@Subsingleton.elim _ (n k l) _ _)

variable [Stable B]

lemma Global.shift {X : (SubLine.cat d t B).Obj} (x : Global X) (n : ℤ) :
    Global ((SubLine.cat d t B).triCat.shift X n) := by
  obtain ⟨Z,⟨i⟩⟩ := x
  exact ⟨(Probe.cat ℚ d B).triCat.shift Z n,⟨((restrict d t B).exact.shift Z n).some ≪≫
    (TriCat.shift_iso i n).some⟩⟩

variable [Finite ι] [TipAPI.{0}]

lemma Summit.bijective (m : Summit s t) (h : s ⊆ t)
    (X : (SubLine.cat d t B).Obj) {Y} (y : Global Y) :
    Function.Bijective ((trim d h B).h.map (X := X) (Y := Y)) := by
  obtain ⟨x,z,k,a,b⟩ := m
  obtain ⟨W,⟨i⟩⟩ := y
  exact postIso _ i (TipAPI.ran k a h b X W)

lemma Summit.noNeg (m : Summit s t) (h : s ⊆ t)
    {X Y : (SubLine.cat d t B).Obj} (y : Global Y)
    (n : (SubLine.cat d s B).NoNeg ((trim d h B).obj X) ((trim d h B).obj Y)) :
    (SubLine.cat d t B).NoNeg X Y := by
  exact pullNoNeg _ _ (trim d h B) (fun k => (m.bijective h X (y.shift k)).1) n

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pane
