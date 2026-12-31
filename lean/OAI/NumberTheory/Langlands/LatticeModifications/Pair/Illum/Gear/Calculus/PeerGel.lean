module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.GelCalculus
public import OAI.NumberTheory.Langlands.DG.SwapDiag

/-!
# Isomorphisms of evaluation gears

Changing a vertex of an enhanced functor by an isomorphism in the homotopy
category does not just identify evaluation there objectwise. The resulting
natural iso between the evaluation functors lifts to their enhancements.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus

open DG _root_.CategoryTheory

variable {A B : DGCat.{0}}

/-- Given transposed evaluation with the correct slices, transport the
vertex iso along its h-functor. The slice at an enhanced functor F is F
itself; hence the transported iso lifts the desired natural iso. -/
private theorem peerOfSlices (f : Enh A ((A ⇉ B) ⇉ B))
    (p : ∀ X : A.Obj, f.ob X = (vert (K := A.bar) B X).enh)
    (q : ∀ F : Enh A B, ((vert (K := (A ⇉ B).bar) B F).post A.bar).obj f = F)
    {x y : A.Obj} (e : x ≅ y) :
    Gel (.ofStrict (vert B (K := A.bar) x)) (.ofStrict (vert B y))
      ((underlying A B).flip.mapIso e) := by
  suffices ∃ j : f.ob x ≅ f.ob y,
      ∀ F : Enh A B, Aligned (atV j.hom F) (F.h.map e.hom) by
    rw [p, p] at this
    exact gel_iff.mpr this
  refine ⟨f.h.mapIso e, fun F => ?_⟩
  exact (Aligned.of_eq ((vert (K := (A ⇉ B).bar) B F).post_h_map f e.hom).symm).trans
    (.enh (q F) _)

theorem peer {x y : A.Obj} (e : x ≅ y) :
    Gel (.ofStrict (vert B (K := A.bar) x)) (.ofStrict (vert B y))
      ((underlying A B).flip.mapIso e) := by
  refine peerOfSlices ((swapDiag (A ⇉ B).bar A.bar B).obj (A ⇉ B).eta) ?_ ?_ e
  · intro X
    exact congrArg (fun T => Strict.obj T (A ⇉ B).eta)
      (vert_swap (A ⇉ B).bar A.bar B X)
  · intro F
    exact congrArg (fun T => Strict.obj T (A ⇉ B).eta)
      (post_vert_swap (A ⇉ B).bar A.bar B F)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus
