module

public import OAI.NumberTheory.Langlands.Tile.Patch
public import OAI.LinearAlgebra.Langlands.PrimitiveVec.Prim

/-! Tile patches along vectors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tile

variable {R P S ι : Type} [CommRing R] [CommRing P] [CommRing S]
  (T : Tile R P S)

def colMap (c : ι → R) : R →+ (ι → R) where
  toFun x := x • c
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul ..

/-- Column patch: differences of lifts acting on a column. -/
def col (c : ι → R) : Body (ι → R) := T.patch.push (colMap c)

variable [Fintype ι]

def rowMap (r : ι → R) : (ι → R) →+ R where
  toFun x := r ⬝ᵥ x
  map_zero' := dotProduct_zero _
  map_add' _ _ := dotProduct_add ..

/-- Row patch: any vectors whose evaluation by the row is a difference of lifts. -/
def row (r : ι → R) : Body (ι → R) := T.patch.comap (rowMap r)

theorem mem_row (r x : ι → R) :
    x ∈ T.row r ↔ r ⬝ᵥ x ∈ T.patch := Iff.rfl

end OAI.NumberTheory.Langlands.Tile
