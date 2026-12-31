module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pinion
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sill
public import OAI.NumberTheory.Langlands.Price.IntegralRead
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-!
# Unfolded positive tests on a flash
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

/-- A gated test arrow, from a lit object to the dressed operation.
We keep the enhancements for the arrow going into the composite. -/
structure Flash (X : Dial) where
  T : Enh X.C X.C
  U : Enh X.C X.C
  run : T ⟶ U
  lamp : Enh X.C X.C
  dress : Enh X.C X.C
  lead : lamp ⟶ dress.comp T

variable {X : Dial} {d : ℕ} (L : Flash X)

abbrev Flash.beta : L.T.h ⟶ L.U.h := (underlying _ _).map L.run

/-- Directed ray on one object. -/
def Flash.ray (v : X.C.Obj) : L.lamp.ob v ⟶ L.dress.ob (L.U.ob v) :=
  atV L.lead v ≫ L.dress.h.map (atV L.run v)

/-- Kinematic checks. -/
structure Flash.Funded (m : Meter) (a b r : ℝ) : Prop where
  lamp : X.Shows X (DMap.mk L.lamp) 1
  dress : X.Shows X (DMap.mk L.dress) r
  clutch : m.Clutches X X L.U.ob a b r

/-- Reading at x. -/
abbrev Sonar.listenAt (s : Sonar d X) (x : ℚ) :=
  s.see.h ⋙ tap d s.C x

variable (s : Sonar d X)
    {W : Ac.{0}} [Abel W] [Measured W] (H : AF s.C.triCat.ac W)

abbrev Sonar.bill (x : ℚ) {v w : X.C.Obj} (f : v ⟶ w) :=
  H.map (s.C.triCat.packMor ((s.listenAt x).map f))


/-- Test (possibly shortened home v). Compare a full home w:
upon reading the ray there, the endpoints must be pure.
A phase-bound map into it (not required to be monic) detects the
ray with little loss on the degree-zero input, as measured in the
abelian reading category. -/
def Flash.Lit (ε : ℝ) (v : X.C.Obj) (x : ℚ) : Prop :=
  ∃ (w : X.C.Obj) (i : v ⟶ w),
    Sill (C := X.C.triCat) v w ∧
    s.base.P.Icc 0 0 ((s.listenAt x).obj (L.lamp.ob w)) ∧
    s.base.P.Icc 0 0 ((s.listenAt x).obj (L.dress.ob (L.U.ob w))) ∧
    (len W).sb (s.bill H x (L.lamp.h.map i ≫ L.ray w)).ker ≤
      (ε/2) * len W (H (s.C.triCat.pack ((s.listenAt x).obj (L.lamp.ob v))))

/-- Flash-backed pinion. -/
def Flash.pinion (G : X.C ⟶ X.C) : Pinion X X where
  src := DMap.mk L.lamp
  tgt v := L.dress.ob (L.U.ob v)
  ray v := (DMap.objMk L.lamp v).hom ≫ L.ray v
  cone := G

def Flash.Processed (G : X.C ⟶ X.C) : Prop :=
  ∀ v, ∃ f : _ ⟶ G.obj v, X.C.triCat.tri (L.ray v) f

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
