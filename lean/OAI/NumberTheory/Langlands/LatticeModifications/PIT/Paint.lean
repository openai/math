module
import OAI.NumberTheory.Langlands.StringDiagramTactic

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tint

/-!
# Painting panel operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Stamping
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {R R' : Graded N Grade}
variable {S : Tokens}

theorem paste_acts (c : R.Covers R' S) : (pasteDye R R').Acts S where
  unit := by
    have h := ArrowEq.seq (ArrowEq.rfl (f := R.unit.hom)) (paste_arrow _ (c.obj (.zero S)))
    rw [Mor.seq_aid] at h
    exact (h.symm.trans c.unit).eq
  mul e x y := by
    have hg := paste_arrow _ (c.obj x)
    have hh := paste_arrow _ (c.obj y)
    have hk := paste_arrow _ (c.obj (e ▸ x.add y))
    have l := ArrowEq.seq (ArrowEq.rfl (f := R.mul e)) hk
    rw [Mor.seq_aid] at l
    have r := ArrowEq.seq (hg.tensor hh) (c.mul e x y)
    rw [tMap_aid, Mor.aid_seq] at r
    exact (l.symm.trans r).eq

namespace Dye.Acts
variable {f : Dye R R'} (h : f.Acts S)
include h

theorem still_paint (X : N) :
    still R X ≫ₐ f _ ▷ₐ X = still R' X := by
  have u (d : Grade) (e : 0 = d) :
      castArrow rfl (congrArg R.v e) R.unit.hom ≫ₐ f d =
        castArrow rfl (congrArg R'.v e) R'.unit.hom := by
    cases e; exact h.unit
  have s : R.book.unit ≫ₐ f _ = R'.book.unit := by
    simp only [Graded.book]
    exact u _ deg_empty.symm
  rw [still, Mor.seq_assoc]
  erw [← wr_seq, s]
  rfl

theorem arrow_paint {A} (v : R.Mover A) (b) :
    arrow v b ≫ₐ f _ ▷ₐ _ = arrow (f.spark v) b := by
  cases b
  · exact h.still_paint _
  · rfl

theorem wrap_paint {A B : Tokens} {X Y : N}
    (x : Mor X (R.v (deg A) ⊗ₒ X)) (y : Mor Y (R.v (deg B) ⊗ₒ Y))
    (a : A ⊆ S) (b : B ⊆ S) (D) :
    wrap x y D ≫ₐ f _ ▷ₐ _ =
      wrap (x ≫ₐ f _ ▷ₐ _) (y ≫ₐ f _ ▷ₐ _) D := by
  have m : R.book.mul A B D ≫ₐ f _ = f _ ⊗ₐ f _ ≫ₐ R'.book.mul A B D := by
    by_cases e : deg A + deg B = deg D
    · simp only [Graded.book, dite_eq_left e]
      exact h.mul e (.deg a) (.deg b)
    · simp only [Graded.book, dite_eq_right e, Mor.zero_seq, Mor.seq_zero]

  refine Eq.trans (b := x ⊗ₐ y ≫ₐ Palet.swim (R.book.mul A B D ≫ₐ f _) _ _) ?_ ?_
  · unfold wrap Palet.swim Palet.plug
    strings!
  · erw [m]
    unfold wrap Palet.swim Palet.plug
    strings!

theorem drive_paint {J β : Type} (P : Panel R J β) (leg : ∀ j, P.word j ⊆ S)
    (d w xs A) :
    P.drive d w xs A ≫ₐ f _ ▷ₐ _ = (P.dye f).drive d w xs A := by
  induction xs generalizing A with
  | nil =>
    by_cases e : A = ∅
    · subst A
      simp only [Panel.drive]
      exact h.still_paint _
    · simp only [Panel.drive, dite_eq_right e, Mor.zero_seq]
      rfl
  | cons a xs ih =>
    have u : P.bag (Panel.keys xs d w) ⊆ S :=
      Finset.biUnion_subset.mpr fun _ _ => leg _
    have v : pay (P.word a.1) (Panel.lit d w a) ⊆ S := by
      cases Panel.lit d w a
      · exact Finset.empty_subset _
      · exact leg _
    rw [Panel.drive, Panel.drive]
    erw [h.wrap_paint _ _ u v, ih, h.arrow_paint]
    rfl

end Dye.Acts

theorem tintLaw : TintLaw where
  paste := paste_acts
  grab := by
    intro B R R' J β _ _ P f S d w h leg
    let D := P.dye f
    have t : P.steer d w ≫ₐ f _ ▷ₐ _ = D.steer d w :=
      h.drive_paint P leg ..
    change B.F.map (P.steer d w ≫ₐ (tBraid ..).hom) ≫ₐ _ =
      B.F.map (D.steer d w ≫ₐ (tBraid ..).hom)
    erw [← t, ← AF.map_seq]
    congr 1
    strings!

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
