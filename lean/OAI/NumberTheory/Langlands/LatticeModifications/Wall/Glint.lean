module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Together
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.LamplightTracks

/-!
# Projection to the reed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Lamp

namespace Reframe.Equivariant

variable {R : Roster} {S : Shape R}
  {X Y Z : Space R.k} {p : X ⟶ S.inputs} {q : Y ⟶ S.inputs} {r : Z ⟶ S.inputs}
  {l m n : ℕ∞} {A : Reframe l p} {B : Reframe m q} {C : Reframe n r}

lemma together {f g} (a : A.Equivariant B f) (b : A.Equivariant B g)
    (e : f = g) : Together a.map b.map := ⟨e,a.gd_congr b e⟩

lemma together_trans {f g} (a : A.Equivariant B f) (b : B.Equivariant C g) :
    Together (a.map.trans b.map) (a.trans b).map := by
  rw [gd_trans]
  exact .refl _

end Reframe.Equivariant

namespace Ordnance.Cell

variable {R : Roster} {S : Shape R} {A : Ordnance S} {r s : Reed S}

def glint (X : A.Cell r.layer) :=
  X.M.special.gdMap.trans r.openDry_equivariant.map

lemma Arrow.Tracks.glint {X : A.Cell r.layer} {Y : A.Cell s.layer}
    {a : X.Arrow Y} {f : s.Map r}
    (h : a.Tracks f) :
    Together (a.transplant.map.trans X.glint) (Y.glint.trans f.eqv.map) := by
  have x := X.M.special.equivariant
  have y := Y.M.special.equivariant
  have g := a.special.equivariant
  refine ((x.together_trans r.openDry_equivariant).pre g.map).trans ?_
  refine (g.together_trans _).trans ?_
  refine Together.trans ?_ ((y.together_trans s.openDry_equivariant).post f.eqv.map).symm
  refine Together.trans ?_ ((y.trans s.openDry_equivariant).together_trans f.eqv).symm
  refine Reframe.Equivariant.together _ _ ?_
  rw [← Category.assoc, a.special.over, Category.assoc, Category.assoc]
  exact congrArg (Y.M.special.map ≫ ·) h

end Ordnance.Cell

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
