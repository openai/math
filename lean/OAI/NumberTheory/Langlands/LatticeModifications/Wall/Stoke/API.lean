module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hasse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film.Kindling
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Component
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Tongs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Approx

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke

open _root_.CategoryTheory AG Space GD
variable {R : Roster} {S : Shape R} {D : Setting R}
variable {A : Ordnance S}
open Filter Ordnance
open TopologicalSpace

/-- Approximation by classes passing the Film (partial-marker section) test. -/
def Test {P : Layer S} (r : Reading D P) {Z : Special P}
    (N : EPicR Z.gd) : Prop :=
  Approx {L | Film.CanBurn ⟨P,r,Z⟩ L} N

variable (X : A.Rig) (J : EPicR X.farm.special.gd) (x : X.farm.special.space.Pt)

/-- General stage hypothesis. After a refinement of the reading layer
and pullback, each point above x reached by a stage on which the line passes Test. -/
def Beacon : Prop :=
  ∃ (P : Layer S) (r : Reading A.D P) (f : P.Map X.O),
    P.Valid ∧ f.Reads r X.r ∧
    ∀ q, ptMap (proj f X.farm.special).map q = x →
      ∃ (Z : Special P) (a : Special.Map f Z X.farm.special), Z.Valid ∧
        q ∈ Set.range (ptMap (enter a).map) ∧ Test r (collect a J)

/-- Test on strict transforms. Another model Y mapping to X;
on each component dominating x's component (x generic), the line passes Test. -/
def Strict : Prop :=
  ∃ (P : Layer S) (r : Reading A.D P)
    (T : Trait S) (Y : Model P T) (a : Y.Map X.M),
    Y.Valid ∧ a.layer.Reads r X.r ∧
    ∀ y ∈ genericPoints Y.special.space.Pt, ptMap a.special.map y = x →
      ∀ h : Y.special.Shelters (closure {y}), h.piece.Valid →
        Test r (collect h.map (collect a.special J))


/-- Component corresponding to x; phrased to match district through its image. -/
def sector : Set X.farm.special.space.Pt :=
  {z | ptMap X.farm.spIncl x ⤳ ptMap X.farm.spIncl z}

structure StageLaw : Prop where
  sound {J : _} {x : _} : Beacon X J x → X.Smolders (sector X x) J
  strict {J : _} {x : _} : IsMin x → Strict X J x → Beacon X J x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
