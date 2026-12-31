module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MarkerPiece.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Detect
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}


open Rain

namespace Clasp

/-- A finite technology tuned to all true markers of radius a. -/
structure Focus (c : Clasp S) (a m : ℕ) where
  aligns {A : R.Alg} [PerfectRing A R.p] (b : Badge S A) (z : c.Z A) : Prop
  low {A : R.Alg} [PerfectRing A R.p] {b : Badge S A} {z} :
    aligns b z → b.low c.l = c.f.app z
  rel {P : Prism R.k} {b : Badge S P.R} {z} :
    aligns b z → c.rel P b.inspector z
  map {A B : R.Alg} [PerfectRing A R.p] [PerfectRing B R.p]
    (φ : A ⟶ B) {b : Badge S A} {z} :
    aligns b z → aligns (b.map φ) (c.Z.map φ z)
  total {A : R.Alg} [PerfectRing A R.p] (b : Badge S A) :
    (∃ z, aligns b z) ↔ S.PoleBound b.pole a
  unique {A : R.Alg} [PerfectRing A R.p] {b : Badge S A} {z w} :
    aligns b z → aligns b w → z = w
  lift {A : R.Alg} [PerfectRing A R.p] (z : c.Z A) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B),
      φ.hom.toRingHom.Flat ∧ Function.Surjective (primeMap φ) ∧
      ∃ b, aligns b (c.Z.map φ z)
  act {A : R.Alg} [PerfectRing A R.p] {b : Badge S A} {z}
    (k : aligns b z) (u hu) :
    aligns (b.act u hu) (c.act.act (b.arrow u hu c.l) z (low k))
  close {A : R.Alg} [PerfectRing A R.p] {b b' : Badge S A} {z} :
    aligns b z → aligns b' z →
      ∃ u h, b' = b.act u h ∧ Actor.lower (m:=m) le_top u = 1

namespace Focus

variable {a m} {c : Clasp S} (F : c.Focus a m) [PerfectRing A R.p]

lemma bridge (e : (m : ℕ∞) ≤ c.l)
    {b b' : Badge S A} {z z'} (k : F.aligns b z) (k' : F.aligns b' z')
    (g : (S.gd c.l).arr A) (h) (r : c.act.act g z h = z') :
    ∃ u h, b.act u h = b' ∧ Actor.lower le_top u = Actor.lower e g.actor := by
  obtain ⟨v,hv,t⟩ := S.climbActor le_top g.fits
  have eg : b.arrow v hv c.l = g := Reframe.Arrow.ext ((F.low k).trans h.symm) t
  have u := F.act k v hv
  simp only [eg,r] at u
  obtain ⟨w,hw,j,p⟩ := F.close u k'
  refine ⟨w*v,hw.mul hv,(b.act_mul ..).trans j.symm,?_⟩
  rw [map_mul,p,one_mul,← t,Actor.lower_lower]

end Focus
end Clasp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
