module
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.DG.Deg

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Sheaf
public import OAI.NumberTheory.Langlands.DG.TwHull

/-!
# Paired cells from projectives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}


open DGCat

variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]

private lemma thin {D : Type} [Category.{0} D] {X Y Z : D} (h : Subsingleton (X ⟶ Y))
    (e : Y ≅ Z) : Subsingleton (X ⟶ Z) :=
  ⟨fun _ _ => (cancel_mono e.inv).mp (Subsingleton.elim ..)⟩

private lemma cpx_thin (a b : C) (n : ℤ) (k : n ≠ 0) :
    Subsingleton ((cpx.ι _).obj a ⟶ (cpx C).triCat.shift ((cpx.ι _).obj b) n) := by
  let X := (lin.ι _).obj a
  let Y := (lin.ι _).obj b
  let L := (lin C).hom X Y
  have z (f : L.cycles n) : f = 0 :=
    Subtype.ext (by_contra fun h => k (Deg.unique f.2.1 (lin.deg ..) h))
  have : Subsingleton (L.cycles n) := ⟨fun x y => (z x).trans (z y).symm⟩
  have : Subsingleton (L.H n) := (L.π_surjective n).subsingleton
  let s := (cpx C).shift ((cpx.ι _).obj b) n
  refine thin ?_ s.tri_iso.some
  exact ((s.target _).surjective.comp (tw.ι_qff _ X Y n).2).subsingleton


private lemma cpx_bij (a b : C) : BijHom (cpx.ι C) a b :=
  have : (tw.ι (lin C)).h.Full := (tw.ι_qff _).full
  have : (tw.ι (lin C)).h.Faithful := (tw.ι_qff _).faithful
  let F := lin.ι C ⋙ (tw.ι _).h
  ⟨F.map_injective,F.map_surjective⟩

def Solid (X : Month U A) := ∀ᶠ i in U.f, Lifts (X.val i)

variable [Db.Law]

private lemma Solid.thin {X : Month U A} (h : Solid X) (Y) (n : ℤ) (k : n ≠ 0) :
    Subsingleton ((seed U A).obj X ⟶ (yard U A).triCat.shift ((seed U A).obj Y) n) := by
  rcases k.lt_or_gt with a|p
  · exact (noNeg_shift _).mp (neg_seed X Y) n a
  constructor
  intro f g
  apply Stem.ext
  filter_upwards [h,shift_year ((seed U A).obj Y) n] with i x e
  exact (cancel_mono e.some.hom).mp
    ((positive_zero x n p _).trans (positive_zero x n p _).symm)

variable {X : C ⥤ Month U A} {F : (cpx C ⇉ yard U A).Obj}

lemma solid_pair (e : cpx.ι _ ⋙ F.h = X ⋙ seed U A) (a b : C)
    (x : Solid (X.obj a)) (y : BijHom X a b) :
    Paired F ((cpx.ι _).obj a) ((cpx.ι _).obj b) := by
  intro n
  by_cases k : n = 0
  · rw [k, TriCat.shift_zero]
    have h : BijHom (cpx.ι _ ⋙ F.h) a b := by
      rw [e]
      change Function.Bijective ((seed U A).map ∘ X.map)
      exact Function.Bijective.comp
        ⟨(seed U A).map_injective, (seed U A).map_surjective⟩ y
    exact (Function.Bijective.of_comp_iff _ (cpx_bij a b)).mp h
  have q : Subsingleton ((cpx.ι _ ⋙ F.h).obj a ⟶
      (yard U A).triCat.shift ((cpx.ι _ ⋙ F.h).obj b) n) := by
    rw [e]; exact x.thin _ n k
  have w := thin q (F.exact.shift _ n).some.symm
  exact ⟨fun _ _ _ => @Subsingleton.elim _ (cpx_thin a b n k) _ _,
    fun _ => ⟨0,@Subsingleton.elim _ w _ _⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
