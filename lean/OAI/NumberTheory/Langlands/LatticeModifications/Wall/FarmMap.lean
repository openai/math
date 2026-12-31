module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine

/-!
# Equivariant refinements

Maps for fixed trait inputs with total equivariance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG

variable {R : Roster} {S : Shape R} {O P Q : Layer S}

def Special.Map.gdMap {f : O.Map P} {X : Special O} {Y : Special P}
    (a : Map f X Y) : GD.Map X.gd Y.gd a.map := a.equivariant.map

namespace Farm

structure Map (X : Farm O) (Y : Farm P) where
  layer : O.Map P
  map : X.space ⟶ Y.space
  t {A} (x : X.space A) : Y.t.app (map.app x) = (R.ram layer.e).app (X.t.app x)
  gdMap : GD.Map X.gd Y.gd map
  special : Special.Map layer X.special Y.special
  comm : special.map ≫ Y.spIncl = X.spIncl ≫ map
  comm_arr : special.gdMap.arr ≫ Y.gdSp.arr = X.gdSp.arr ≫ gdMap.arr

end Farm
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
