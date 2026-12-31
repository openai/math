module
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import Mathlib.CategoryTheory.HomCongr
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
import OAI.NumberTheory.Langlands.TriCat.StableImage

public import OAI.NumberTheory.Langlands.StableFF
public import OAI.NumberTheory.Langlands.DG.Strictify
public import OAI.NumberTheory.Langlands.DG.Underlying
public import OAI.NumberTheory.Langlands.TriCat.TriShift

/-!
# Stability of pairwise full faithfulness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG


open DGCat

private lemma bij_iso {A B : Type} [Category.{0} A] [Category.{0} B]
    {F G : A ⥤ B} (e : F ≅ G) (X Y : A) :
    BijHom F X Y ↔ BijHom G X Y := by
  let u := Iso.homCongr (e.app X) (e.app Y)
  have w : u ∘ F.map = G.map := by
    funext f
    change e.inv.app X ≫ F.map f ≫ e.hom.app Y = _
    rw [e.hom.naturality]
    simp
  unfold BijHom
  rw [← w,u.bijective.of_comp_iff']

variable {C D : DGCat.{0}} [Stable C]

def Paired (F : Enh C D) (X Y : C.Obj) : Prop :=
  ∀ n, BijHom F.h X (C.triCat.shift Y n)

lemma Paired.bij {F : Enh C D} {X Y} (p : Paired F X Y) : BijHom F.h X Y := by
  simpa using p 0

variable {R : DGCat.{0}} [Stable R]

private lemma pair_strict (F : Enh C D) (q : Strict R D) (H : C.Obj ⥤ R.Obj)
    [H.Full] [H.Faithful] (ex : TriCat.Exact (C := C.triCat) (D := R.triCat) H)
    (e : F.h ≅ H ⋙ q.h) (X Y : C.Obj) :
    Paired F X Y ↔ q.QPair (H.obj X) (H.obj Y) := by
  have w (Z : C.Obj) : BijHom F.h X Z ↔ BijHom q.h (H.obj X) (H.obj Z) :=
    (bij_iso e _ _).trans
      (Function.Bijective.of_comp_iff q.h.map ⟨H.map_injective,H.map_surjective⟩)
  have u (n) (s : R.Shift (H.obj Y) n) :
      BijHom F.h X (C.triCat.shift Y n) ↔ BijHom q.h (H.obj X) s.obj :=
    (w _).trans (bijHom_iso _ (.refl _) ((ex.shift ..).some ≪≫ s.tri_iso.some.symm))
  rw [q.qpair_iff_r]
  exact ⟨fun h n s => (u n s).mp (h n),
    fun h n => (u n (R.shift _ n)).mpr (h _ _)⟩

lemma paired_stable [StrictifyLaw] [Stable D] (F : Enh C D) (X : C.Obj) :
    C.triCat.Stable (Paired F X) ∧ C.triCat.Stable (fun Y => Paired F Y X) := by
  obtain ⟨R,p,q,s,h,⟨i⟩⟩ := F.strictify
  have := h.isEquivalence
  have u := underlyingIso i
  rw [Obj.comp_h, Strict.enh_h, Strict.enh_h] at u
  let E := p.h.asEquivalence
  let H := E.inverse
  let e : F.h ≅ H ⋙ q.h :=
    Functor.isoWhiskerRight E.counitIso.symm F.h ≪≫ Functor.isoWhiskerLeft H u
  have ex : TriCat.Exact (C := C.triCat) (D := R.triCat) H :=
    fun _ _ _ _ _ t => p.exact.reflect_tri
      (((TriCat.exact_id C.triCat).of_iso E.counitIso.symm) t)
  exact ⟨((q.stable_qpair_r (H.obj X)).comap ex).congr
      (fun Y => (pair_strict F q H ex e X Y).symm),
    ((q.stable_qpair_l (H.obj X)).comap ex).congr
      (fun Y => (pair_strict F q H ex e Y X).symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
