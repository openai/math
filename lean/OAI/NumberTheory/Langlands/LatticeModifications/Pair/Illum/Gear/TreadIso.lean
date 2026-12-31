module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera

/-! # Gel through packet isomorphisms -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG
variable [Gels] {A B C : DGCat.{0}}

/-- Iso given by whiskering the action of a tester iso. -/
theorem peerLift (f : Gear C (A ⇉ B)) {x y : A.Obj} (e : x ≅ y)
    (i : (f.seq (ofStrict (vert B (K := A.bar) x))).h ≅
      (f.seq (ofStrict (vert B y))).h)
    (h : i.hom = Functor.whiskerLeft _ ((underlying A B).flip.map e.hom)) :
    (f.seq (ofStrict (vert B x))).Gel (f.seq (ofStrict (vert B y))) i := by
  have : i = Functor.isoWhiskerLeft _ ((underlying A B).flip.mapIso e) :=
    Iso.ext h
  rw [this]
  exact (Gels.peer e).pre f

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear
