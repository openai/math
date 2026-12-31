module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Block
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# The tone of a panel

The character value of a panel block, on actors at level 1. No
special-fiber hypotheses needed to define it.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG CategoryTheory JetRing
open Gauge (matrix)

variable {R : Roster} (S : Shape R)
  (i : R.I) (j : (S.profile i).Panel)
  (e : (S.profile i).Factors j) (hi : Bool)
  {A B : R.Alg} {m : ℕ∞}

def tone (u : S.Actor 1 A) : A :=
  let f := (core.proj R.p A).hom.toRingHom.comp
    (residue (show (0 : ℕ∞) < 1 from zero_lt_one))
  (((S.profile i).step j).block e hi (matrix (Gauge.map f ((u i).1 j).1))).det

lemma tone_lower (u : S.Actor m A) (p : 1 ≤ m) :
    S.tone i j e hi (Actor.lower p u) =
      core.proj R.p A (residue (zero_lt_one.trans_le p)
        (((S.profile i).step j).block e hi (matrix ((u i).1 j).1)).det) := by
  let φ := (core.proj R.p A).hom.toRingHom
  have eq := (φ.comp ((residue zero_lt_one).comp (lower p))).map_det
    (((S.profile i).step j).block e hi (matrix ((u i).1 j).1))
  rw [RingHom.comp_apply,RingHom.comp_apply,residue_lower] at eq
  exact eq.symm

lemma map_tone (u : S.Actor 1 A) (f : A ⟶ B) :
    f (S.tone i j e hi u) = S.tone i j e hi (Actor.map f u) := by
  unfold tone
  dsimp only
  let p : (0 : ℕ∞) < 1 := zero_lt_one
  refine (f.hom.toRingHom.map_det _).trans (congrArg
    (fun φ => (((S.profile i).step j).block e hi (matrix (Gauge.map φ ((u i).1 j).1))).det)
    (show f.hom.toRingHom.comp ((core.proj R.p A).hom.toRingHom.comp (residue p)) =
      (core.proj R.p B).hom.toRingHom.comp ((residue p).comp (R.jetMap _ f)) from ?_))
  refine RingHom.ext fun z => ?_
  simp only [Ground.jetMap,RingHom.comp_apply,residue_map]
  exact congrArg (fun g : R.Coord A ⟶ B => g (residue p z)) (core.map_proj R.p f).symm

namespace Rattle

variable {S i} {r : S.Rattle} {u : S.Actor 1 A} {v : r.dst.Actor 1 A}

lemma Rivets.tone_leg (h : r.Rivets u v) (k : (S.profile i).Leg) (c : (r.tip i).Cool k)
    (e : R.E) (hi : Bool) :
    S.tone i (.inl k) e hi u = r.dst.tone i (.inl ((r.tip i).leg k)) e hi v := by
  have eq : (r.dst.profile i).step (.inl ((r.tip i).leg k)) =
      (S.profile i).step (.inl k) := (r.tip i).word_leg k
  unfold tone
  rw [eq,h.cool _ _ c]

lemma Rivets.tone_aux (h : r.Rivets u v) (k : (S.profile i).Aux)
    (e : Unit) (hi : Bool) :
    S.tone i (.inr k) e hi u = r.dst.tone i (.inr k) e hi v := by
  unfold tone
  rw [h.aux]
  rfl

end Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
