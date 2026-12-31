module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Panel

/-!
# Synchronizing reorderings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open FundamentalCurve.Shadow
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {V : Type} {b : Pool V} {L : V → C} {u v : b.Word}

lemma across {e} (h : Screen.Reorder (label := L) u v e)
    {D : Ac.{0}} [Tensor D] (L' : V → D) :
    ∃ g, Screen.Reorder (label := L') u v g := by
  induction h with
  | refl => exact ⟨_,.refl _⟩
  | symm _ ih => exact ⟨_,.symm ih.choose_spec⟩
  | trans _ _ ih jh => exact ⟨_,.trans ih.choose_spec jh.choose_spec⟩
  | pair _ _ _ _ ih jh => exact ⟨_,.pair _ _ ih.choose_spec jh.choose_spec⟩
  | assoc => exact ⟨_,.assoc ..⟩
  | braid => exact ⟨_,.braid ..⟩
  | left => exact ⟨_,.left ..⟩
  | right => exact ⟨_,.right ..⟩
private lemma changeIso {e g} (h : Screen.Reorder (label := L) u v g) (eq : e = g) :
    Screen.Reorder (label := L) u v e := eq ▸ h


lemma forward (S : Scope C) {e} (h : Screen.Reorder (label := L) u v e) :
    Screen.Reorder (label := fun x => S.i (L x)) u v (S.i.iso e) := by
  induction h with
  | refl => exact changeIso (.refl _) (IsoA.ext (S.i.map_aid _))
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact changeIso (.trans ih jh) (IsoA.ext (S.i.map_seq ..))
  | @pair x y x' y' e g _ _ _ _ ih jh =>
    exact changeIso (.pair _ _ ih jh) (IsoA.ext (S.i_tensor ..))
  | assoc => exact changeIso (.assoc ..) (S.i_assoc ..)
  | braid => exact changeIso (.braid ..) (S.i_braid ..)
  | left => exact changeIso (.left ..) (S.i_left ..)
  | right => exact changeIso (.right ..) (S.i_right ..)

variable {S : Scope C} {k : Type} [CommRing k] (F : S.Panel k b L)

include F in
lemma Panel.enlarge (h : u.rows ⊆ v.rows) :
    ∃ (w : b.Word) (p : Disjoint u.rows w.rows), ∃ e,
      Screen.Reorder (label := L) (u.pair w p) v e := by
  obtain ⟨w,p,g,k,_⟩ := F.stable.implements h
  exact ⟨w,p,across k L⟩

lemma Panel.move_up {w : b.Word} {p e}
    (h : Screen.Reorder (label := L) (u.pair w p) v e)
    (f : S.A (u.objAt L) (u.objAt L)) :
    F.put v (S.i.map e.inv ≫ₐ f ▷ₐ S.i (w.objAt L) ≫ₐ S.i.map e.hom) = F.put u f :=
  (F.stable.reorder (forward S h) _).trans
    ((F.stable.pair ..).trans ((congrArg (F.put u f * ·) (F.stable.aid w)).trans (mul_one _)))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
