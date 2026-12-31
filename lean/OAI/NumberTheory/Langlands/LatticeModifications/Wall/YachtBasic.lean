module

public import OAI.NumberTheory.Langlands.Vector
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Needle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cotangent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shear
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
public import OAI.NumberTheory.Langlands.AG.WPCone
public import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec

/-!
# Constant payloads for the contact lower bound

The sail is the projective bundle product of directions.
We keep the fixed panel bases. The yacht is the weighted
projective bundle over it whose affine chart varies vectors
in the chosen directions. Everything is perfected.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Shape
variable {R : Roster}

namespace Shape
variable (S : Shape R)

/-- Panel cotangent space, over the point. -/
abbrev sailForms (j : S.Panel) : QC (pt R.k) :=
  QC.column _ (S.Seat j)

def sailSpace : Space R.k :=
  (DirSpace S.sailForms).perfection R.p

def sailProj : S.sailSpace ⟶ DirSpace S.sailForms :=
  perfection.proj _ _

def sailLine (j : S.Panel) : QC.Line S.sailSpace :=
  (DirSpace.O1 S.sailForms j).pull S.sailProj

def sailQ (j : S.Panel) :
    QC.column _ (S.Seat j) ⟶ (S.sailLine j).sheaf :=
  (QC.pull S.sailProj).map (DirSpace.q _ j)

lemma surjective_sailQ (j : S.Panel) : QC.Surjective (S.sailQ j) :=
  (DirSpace.surjective_q ..).pull _

end Shape

namespace Fan
variable {S : Shape R} (f : Fan S)

def yacht : Space R.k :=
  (DirSpace.peak f.w S.sailForms).perfection R.p

def yachtProj : f.yacht ⟶ DirSpace.peak f.w S.sailForms :=
  perfection.proj _ _

def toSail : f.yacht ⟶ S.sailSpace :=
  Hom.perfection _ (WP.π f.w _)

/-- Line of weight `D`. -/
def yachtLine : QC.Line f.yacht :=
  (WP.line f.w _).pull f.yachtProj

def yachtU : f.yachtLine.sheaf.Sec :=
  (WP.boundary f.w _).pull f.yachtProj

def yachtOpen := f.yacht.onSet f.yachtU.zeroSetᶜ

def yachtEll (j : S.Panel) : QC.Line f.yacht :=
  ((S.sailLine j).pull f.toSail).dual

def yachtEdge (j : S.Panel) : QC.Line f.yacht :=
  ((f.yachtEll j).pow (f.w.mult j)).mul f.yachtLine

def yachtQ (j : S.Panel) :
    QC.column _ (S.Seat j) ⟶ ((S.sailLine j).pull f.toSail).sheaf :=
  (QC.pull f.toSail).map (S.sailQ j)

def yachtPair (j : S.Panel) {A} (x : f.yacht A) (v : (f.yachtEll j).sheaf.obj x) :
    ((S.sailLine j).pull f.toSail).sheaf.obj x →ₗ[A] A := v

abbrev JibPower (j : S.Panel) (V : (f.yachtEdge j).sheaf.Sec)
    (v : ((f.yachtEll j).pull f.yachtOpen.ι).sheaf.Sec) : Prop :=
  V.pull f.yachtOpen.ι =
    (((f.yachtEll j).pull f.yachtOpen.ι).powSec v (f.w.mult j)).tensor
      (f.yachtU.pull f.yachtOpen.ι)

/-- Coordinates used below. -/
structure Jib where
  V (j : S.Panel) : (f.yachtEdge j).sheaf.Sec
  v (j : S.Panel) : ((f.yachtEll j).pull f.yachtOpen.ι).sheaf.Sec
  delta : f.yachtOpen.space ⟶ R.meadow S.Rung
  cover {x} : x ∈ f.yachtU.zeroSet → ∃ j, x ∉ (V j).zeroSet
  power (j) : f.JibPower j (V j) (v j)
  coord {A} (x : f.yachtOpen.space A) (j : S.Panel) (i : S.Seat j) :
    core.proj R.p A (delta.app x (toRung ⟨j.1, j.2, i⟩)) =
      f.yachtPair _ (f.yachtOpen.ι.app x) ((v j).eval x) ((f.yachtQ j).app _ (Pi.single i 1))

abbrev EdgeInvariant (jib : f.Jib)
    {wind : (S.gd 1).Action (prod.fst (Y := S.sailSpace))}
    {hull : (S.gd 1).Action (prod.fst (Y := f.yacht))}
    (equiv : hull.Equivariant wind (GD.refl _) (prod.map (𝟙 _) f.toSail))
    (cloth : Eiger.Thread hull.gd (f.yachtLine.pull prod.snd))
    (j : S.Panel) (p : Eiger.Thread wind.gd ((S.sailLine j).pull prod.snd)) : Prop :=
  (((p.line.pull equiv.map).dual.pow (f.w.mult j)).mul cloth.line).sheaf.Inv
    ((jib.V j).pull prod.snd)

/-- Equivariant packaging over the level-one raw space.
The two projections can be used to pull back
the formulas for directions (on the sail)
and for weights (on the yacht), compatibly. -/
structure Wrap where
  jib : f.Jib
  wind : (S.gd 1).Action (prod.fst (Y := S.sailSpace))
  hull : (S.gd 1).Action (prod.fst (Y := f.yacht))
  equiv : hull.Equivariant wind (GD.refl _) (prod.map (𝟙 _) f.toSail)
  plume (j : S.Panel) :
    Eiger.Thread wind.gd ((S.sailLine j).pull prod.snd)
  plume_q (j : S.Panel) {A} {x y} {a} (h : wind.gd.Edge (A := A) a x y) (z) :
    (S.sailQ j).app y.2 ((S.cotangent j).eqc.act (h.push wind.map) z) =
      (plume j).act h ((S.sailQ j).app x.2 z)
  cloth : Eiger.Thread hull.gd (f.yachtLine.pull prod.snd)
  Uinv : cloth.line.sheaf.Inv (f.yachtU.pull prod.snd)
  Vinv (j : S.Panel) : f.EdgeInvariant jib equiv cloth j (plume j)

end Fan
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
