module

public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.Affine.Low
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
import OAI.NumberTheory.Transcendence.Geo.Affine.LowStalk
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic

/-! # Global forms vanish along thin maps and in high degrees
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace DiffSpace

variable {A B : DiffSpace} {i : ℤ}

private def valAt (A : DiffSpace) (p : A.site.pt) (i : ℤ) :
    (sections.obj A).E i →+ (A.diff.stalk p).cdga.Piece i :=
  ((deRham.data.obj A).sectionEval (Sh.const _ Unit) p ()).f i

private lemma valAt_ext {x y : (sections.obj A).E i}
    (h : ∀ p, valAt A p i x = valAt A p i y) : x = y :=
  CxSh.section_ext (A := deRham.data.obj A) (U := Sh.const _ Unit)
    (fun p _ => h p)

lemma sections_subsingleton
    (h : ∀ p, Subsingleton ((A.diff.stalk p).cdga.Piece i)) :
    Subsingleton ((sections.obj A).E i) :=
  ⟨fun _ _ => valAt_ext fun _ => Subsingleton.elim _ _⟩

lemma sections_zero (f : A ⟶ B)
    (h : ∀ p, (f.allows p).pieceMap i = 0) :
    (sections.map f).f i = 0 := by
  apply AddMonoidHom.ext
  intro x
  change _ = 0
  refine valAt_ext fun p => ?_
  rw [map_zero]
  change (f.allows p).pieceMap i (valAt B _ i x) = 0
  rw [h, LinearMap.zero_apply]

end DiffSpace

namespace Geo

open Opposite

attribute [local irreducible] DiffSpace.sections

lemma NΓ_subsingleton_high {K : Type} [CommRing K] (X : SchFT K) [Smooth X.π] {i : ℤ}
    (h : ∀ x, X.π.rdim x < i) :
    Subsingleton (((NΓ K).obj (op X)).E i) := by
  apply DiffSpace.sections_subsingleton (A := (naiveSpaces K).obj X)
  intro p
  exact ((LogFam.ofSFT _).obj X).piece_subsingleton_of_strict
    (LogSch.unitsMap_strict X.π p) (X.π.smoothAt p) (h p)

lemma NΓ_low {K : Type} [Field K] [CharZero K] {X Y : SchFT K}
    [Smooth X.π] [IsAffine Y.X] (f : X ⟶ Y)
    {n i : ℤ} (low : Y.X.Low (Set.range f.hom) n) (hi : n < i) :
    ((NΓ K).map f.op).f i = 0 := by
  apply DiffSpace.sections_zero ((naiveSpaces K).map f)
  intro p
  let : IsReduced ((LogFam.ofSFT (Sp K)).obj X).X :=
    show IsReduced X.X from Smooth.isReduced X.π
  let : IsAffine ((LogFam.ofSFT (Sp K)).obj Y).X :=
    show IsAffine Y.X from inferInstance
  let char : K →+* X.X.Os p := X.π.spStalk p
  exact LogFam.Map.pieceMap_eq_zero ((LogFam.ofSFT _).map f)
    p char (LogSch.unitsMap_strict X.π) (LogSch.unitsMap_strict Y.π)
    (X.π.smoothAt p) low hi

end Geo

namespace Cell
open Geo ZArrow

attribute [local irreducible] Geo.naive

variable {K : Type} [Field K] [CharZero K]

lemma act_NΓ_low {X Y B : SchFT K} [Smooth X.π] [IsAffine Y.X]
    (u : X ⟶ℤ B) (v : B ⟶ Y)
    {n i : ℤ} (low : Y.X.Low (Set.range v.hom) n) (hi : n < i) :
    (act (NΓ K) (ZArrow.comp u (FreeAbelianGroup.of v))).f i = 0 := by
  induction u using FreeAbelianGroup.induction_on with
  | zero => simp
  | of u =>
    rw [ZArrow.of_comp_of, act_of]
    exact NΓ_low _ (low.subset (Set.range_comp_subset_range u.hom v.hom)) hi
  | neg _ h => rw [ZArrow.neg_comp, map_neg, Cx.neg_f, h, neg_zero]
  | add _ _ h k => rw [ZArrow.add_comp, map_add, Cx.add_f, h, k, add_zero]

lemma pull_NΓ_low {D A : Cell (SchFT K)} (f : D ⟶ A) (n : ℤ)
    (sm : ∀ i, Smooth (D.X i).π) (aff : ∀ j, IsAffine (A.X j).X)
    (low : ∀ i j, ∃ (B : SchFT K) (u : D.X i ⟶ℤ B) (v : B ⟶ A.X j),
      f.f i j = ZArrow.comp u (FreeAbelianGroup.of v) ∧
      (A.X j).X.Low (Set.range v.hom) (n - A.deg j - 1)) :
    (pull (NΓ K) f).f n = 0 := by
  ext x i q
  simp only [val_pull, AddMonoidHom.zero_apply, val_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : A.deg j + q = n
  · obtain ⟨B,u,v,e,l⟩ := low i j
    rw [e, act_NΓ_low (i := q) u v l (by omega), AddMonoidHom.zero_apply]
  rw [x.supp j q h, map_zero]

end Cell
end OAI.NumberTheory.Transcendence
