module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Branches detectable by marks

Consider a branch over a residual atlas. For example the branch could
keep a mark with a bound at finite precision. This file formulates the
properties used for observations with such a branch: a relation to
full marks, and a field-point test saying when related branches agree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape CategoryTheory

variable {R : Roster} {S : Shape R} {A B C : R.Alg}

variable {l : ℕ∞} {Z : Space R.k} {f : Z ⟶ S.atlas l}

def Badge.arrow (b : Badge S A) (a : S.Actor ⊤ A) (h : a.Fits 0) (l : ℕ∞) :
    (S.gd l).arr A :=
  ⟨b.low l, _, h.lower le_top⟩

lemma Badge.tgt_arrow (b : Badge S A) (a h l) :
    (S.gd l).tgt.app (b.arrow a h l) = (b.act a h).low l :=
  (b.low_act ..).symm

structure Detect (P : (S.gd l).Action f) (U : Subgroup R.JAll) where
  rel {A : R.Alg} [PerfectRing A R.p] : Badge S A → Z A → Prop
  over {A : R.Alg} [PerfectRing A R.p] (b : Badge S A) z :
    rel b z → b.low l = f.app z
  act {A : R.Alg} [PerfectRing A R.p] (b : Badge S A) z (h : rel b z) (a ha) :
    rel (b.act a ha) (P.act (b.arrow a ha l) z (over _ _ h))
  map {A B : R.Alg} [PerfectRing A R.p] [PerfectRing B R.p] (φ : A ⟶ B) (b) (z) :
    rel b z → rel (b.map φ) (Z.map φ z)
  lift {A : R.Alg} [PerfectRing A R.p] (x : S.atlas ⊤ A) (z : Z A)
    (hz : (S.forget le_top).app x = f.app z) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B),
      φ.hom.toRingHom.Flat ∧ Function.Surjective (primeMap φ) ∧
      ∃ b, rel b (Z.map φ z) ∧ b.data = (S.atlas ⊤).map φ x
  change {A : R.Alg} [PerfectRing A R.p] (hA : IsField A) (b : Badge S A) z z' (j : R.JAll) :
    rel b z → rel (j • b) z' → (z = z' ↔ j ∈ U)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
