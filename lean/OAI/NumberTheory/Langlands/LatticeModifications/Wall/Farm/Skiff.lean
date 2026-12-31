module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Payload
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tithe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid

/-!
# Geometry over a fixed fibre

Compatible with nominal-cost calibration through any Pier.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable {R : Roster} {S : Shape R} {O : Layer S}
variable [ChowBM R.k] [Biv (Space R.k)]

namespace Farm

/-- Total-space map to the layer and fibre. -/
structure Skiff (M : Farm O) (P : Payload R.k) where
  base : M.space ⟶ O.space
  view : M.space ⟶ P.space

namespace Skiff

variable {M : Farm O} {P : Payload R.k}

def pair (W : M.Skiff P) : M.space ⟶ O.space ×ₛ P.space :=
  Space.prod.lift W.base W.view

variable (W : M.Skiff P)

/-- Equivariant readout at a Pier. -/
structure Readout (Y : P.Pier S O.level) where
  map : M.special.space ⟶ Y.space
  actor : GD.Map M.special.gd Y.gd map
  base : map ≫ Y.base = M.special.base
  arr : actor.arr ≫ Y.actor.arr = M.special.baseMap.arr
  view : map ≫ Y.view = M.spIncl ≫ W.view

variable [ChartChow R.k] [Good (pt R.k)]

/-- Geometry for specifying a canonical current. Only the readout
(not validity) remembers the map to any Pier. -/
structure Valid : Prop where
  layer : O.Valid
  high : 0 < O.level
  payload : P.Valid
  param : W.base ≫ O.t = M.t
  cart : IsPullback M.spIncl M.special.map W.base O.spIncl
  proper : PQPProper W.pair
  iso : IsoAbove W.pair (ptMap (Space.prod.fst ..) ⁻¹' O.generic)
  fertile : M.Fertile (S.dim + P.dim)

end Skiff
end Farm
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
