module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Garnish
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Idlers
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Morsel
import OAI.NumberTheory.Langlands.LatticeModifications.Unblur
import OAI.NumberTheory.Langlands.OrientKnot
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Stickers on words

Suppose we know a portion on all the left word packets of a
specific word (varying the battery), as the whiskering of a
word-level charge. The peel on any mixed word projecting to that
word is then computed by extending the charge across the
complement, then whiskering.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}
    {p : Lamps M} {S T : Finset ℕ}

private def sideDish (A : I → Tokens)
    (u : ∀ i, (p i).Cut (M.V i (A i)))
    (x : ∀ i, Atom (M.N i) Grade)
    (e : ∀ i, deg (A i) = (x i).g) : Sides p (fun i => .single (x i)) :=
  fun i => ((p i).eval.map (M.into i (.single (x i)) ())).push
    (((p i).eval.map ((M.R i).swing (x i) (e i))).push
      ((p i).wr (u i) (x i).aux))

private lemma on_words (A : I → Tokens) (u : ∀ i, (p i).Cut (M.V i (A i)))
    (E : Battery M) :
    sideDish A u (fun i => ⟨deg (A i), E i⟩) (fun _ => rfl) =
      garnish p A u E := by
  funext i
  erw [sideDish, Graded.swing_rfl, garnish, AF.map_seq, Mor.seq_push]
  rfl

private lemma dish [Serre.Available.{0}] {U : UFrame I} {z : Qty}
    (A : I → Tokens) (u : ∀ i, (p i).Cut (M.V i (A i)))
    (r : Portion U p)
    (h : ∀ E : Battery M, HasRoom U p (.word A E) →
      morsel U p (garnish p A u E) = r z (.word A E))
    (x : ∀ i, Atom (M.N i) Grade) (e : ∀ i, deg (A i) = (x i).g)
    (t : HasRoom U p (fun i => .single (x i))) :
    morsel U p (sideDish A u x e) = r z _ := by
  obtain ⟨E,rfl⟩ : ∃ E : Battery M, x = fun i => ⟨deg (A i), E i⟩ := by
    refine ⟨fun i => (x i).aux, funext fun i => ?_⟩
    rw [e i]
  rw [on_words]
  exact h E t

private lemma add_deg (d : Disjoint S T) {C : Tokens}
    (h : Grade.Stays (deg C) (S ∪ T)) :
    deg (C.onSlots S) + deg (C.onSlots T) = deg C := by
  rw [← Grade.onSlots_deg, ← Grade.onSlots_deg]
  funext t
  rw [Pi.add_apply, Grade.onSlots, Grade.onSlots]
  split
  · next m => rw [ite_eq_right (Finset.disjoint_left.mp d m), add_zero]
  · next m =>
    rw [zero_add]
    split
    · rfl
    · next n => exact (h t (by simp [m,n])).symm

private lemma into_unblur (a : Batch M.N) (S : Finset ℕ) (p : Lamps M)
    (i : I) (j : (a i).idx) :
    (p i).eval.map (M.into i (M.blur S a i) j) ≫ₐ (M.unblur S a).map p i =
      (p i).eval.map (((a i).term j).refocus (M.R i) S) ≫ₐ
      (p i).eval.map (M.into i (a i) j) := by
  change _ ≫ₐ (p i).eye.map (M.fire i ((a i).unblur _ _ _)) = _
  rw [M.fire_unblur, Bench.Eye.map_passive, ← AF.map_seq, ← AF.map_seq]
  exact congrArg (p i).eval.map
    (bipro.incl_map (fun j => ((a i).term j).refocus (M.R i) S) j)

private lemma push_dish (A B C : I → Tokens)
    (u : ∀ i, (p i).Cut (M.V i (A i)))
    (x : ∀ i, Atom (M.N i) Grade)
    (hA : ∀ i, deg (A i) = ((x i).blur (M.R i) S).g)
    (hC : ∀ i, deg (C i) = (x i).g)
    (i : I)
    (e : deg (A i) + deg (B i) = deg (C i)) (g : (p i).Bright) :
    ((M.unblur S (fun i => .single (x i))).map p i).push
        (sideDish A u _ hA i) =
      sideDish C (gravitate p A B C u) x hC i := by
  rw [sideDish, sideDish, ← Mor.seq_push]
  erw [into_unblur (fun i => .single (x i)) S p i (), Mor.seq_push]
  apply congrArg ((p i).eval.map _).push
  rw [gravitate, M.book_mul_cast _ _ _ _ e]
  exact Fissure.swing_refocus (M.R i) g (x i) S e (hA i) (hC i) (u i)

lemma Peeler.garnish [Serre.Available.{0}] {s : Station I}
    (k : Peeler s p S T) (g : ∀ i, (p i).Bright) :
    GarnishLaw s p S T := by
  intro x C F t A B u r h
  let a (i : I) : Atom (M.N i) Grade := ⟨deg (C i), F i⟩
  have e : ∀ i, deg (A i) = ((a i).blur (M.R i) S).g :=
    fun _ => (Grade.onSlots_deg ..).symm
  let w : Sides p (M.blur S (.word C F)) := sideDish A u _ e
  obtain ⟨_,c⟩ := k.cal
  have room : HasRoom s.U p _ := c.hasRoom (k.swarm t)
  have eq : morsel s.U p w = r (x.onSlots S) (M.blur S (.word C F)) :=
    dish A u r h _ e room
  rw [← on_words, Portion.peel, ← eq, ← morsel_push room t.holds]
  exact morsel_congr (Eventually.mono (k.stay t) fun i hi =>
    (push_dish A B C u a e (fun _ => rfl) i
      (add_deg k.sep (hi ())) (g i)).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
