module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Needle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

/-!
# Peak bodies

Stages in a common setting. A dock relates a peak stage to a unary one.
They are over the same central slot (same setting, trait and activation),
prior to any offset bookkeeping.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Shape
variable {R : Roster} {S : Shape R}

namespace Ordnance

/-- Raw peak stage. The eventual stock uses only stages coming from
a specific construction with extra properties. -/
structure PeakBody (A : Ordnance S) (f : Fan S) where
  O : Layer S
  r : Reading A.D O
  pos : 0 < (O.level:ℕ∞)
  high : A.floor ≤ O.level
  P : Needle O pos A.T f
  sound : P.Sound A.N

variable {A : Ordnance S} {f : Fan S}

namespace PeakBody

variable (X Y : A.PeakBody f)

abbrev screen : Screen A.D S := ⟨X.O, X.r⟩

abbrev farm : Farm X.O := X.P.farm

abbrev port : X.farm.space ⟶ X.O.space := X.P.sil.map

structure Arrow where
  phi : Farm.Map Y.farm X.farm
  over : phi.map ≫ X.port = Y.port ≫ phi.layer.map
  dir : phi.map ≫ X.P.dir = Y.P.dir
  unit : phi.layer.e = 1
  reads : phi.layer.Reads Y.r X.r
  xi : EPicR.pull phi.special.gdMap X.P.xi = Y.P.xi

end PeakBody

/-- A dock of Y at X. -/
structure Rig.Dock (X : A.Rig) (Y : A.PeakBody f) where
  phi : Farm.Map Y.farm X.farm
  over : phi.map ≫ X.M.map = Y.port ≫ phi.layer.map
  unit : phi.layer.e = 1
  reads : phi.layer.Reads Y.r X.r

/-- Peak extension by the weighted projective bundle, here only requiring
the product description of total spaces. -/
structure Rig.Dock.Cardinal {X : A.Rig} {Y : A.PeakBody f} (d : X.Dock Y) : Prop where
  layer : IsIso d.phi.layer.map
  product : IsIso (Space.prod.lift d.phi.map Y.P.dir)

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
