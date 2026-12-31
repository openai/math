module

public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.MeadowIso
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Platform

/-! Absolute orientations on raw matrix spaces and wing charts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Ground

variable (G : Ground) (ι : Type)

/-- Projection by core coordinates to ordinary affine space. -/
def meadowFlat : G.meadow ι ⟶ G.unitFlat ι :=
  G.meadowPerf ι ≫ perfection.proj G.p _

lemma meadowFlat_app {A : G.Alg} (v : G.meadow ι A) :
    (G.meadowFlat ι).app v = ((), fun i => core.proj _ _ (v i)) :=
  G.meadowPerf_app ι v

variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]

open Classical in
/-- Absolute meadow orientation: ordinary normalization in core coordinates. -/
def meadowOp : Op (toPt (G.meadow ι)) :=
  if h : BEquiv (G.meadowFlat ι)
  then (flatOp (toPt (G.unitFlat ι))).thenAs h.op (Subsingleton.elim ..)
  else 0

/-- Absolute orientation from a chart (to be used when open). -/
def chartOp {X : Space G.k} (f : X ⟶ G.meadow ι) : Op (toPt X) :=
  (G.meadowOp ι).thenAs (flatOp f) (Subsingleton.elim ..)

end Ground

namespace Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  (S : Shape R) (l : ℕ)

/-- Absolute raw atlas orientation: ordinary measure
in Teich increment coordinates. -/
def atlasOp [NeZero l] : Op (toPt (S.atlas l)) :=
  R.chartOp _ (S.reed l)

/-- Loft orientation. -/
def loftOp : Op (toPt (S.loft l)) :=
  R.chartOp _ (S.loftIncl l)

/-- Platform orientation. -/
def platformOp [NeZero l] : Op (toPt (S.Platform l)) :=
  R.chartOp _ (S.pins l)

end Shape

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
