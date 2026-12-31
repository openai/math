module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Supply
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Ray
public import OAI.ArithmeticGeometry.Langlands.Pack.Arithmetic

/-!
# Integer packing interface

A mission with sensor supply satisfies the local packing criterion,
for the scalar trace powered at weight `d`. This is the geometric
`LocalPack` input to the arithmetic argument.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open ArithmeticGeometry.Langlands

class ParcelAPI : Prop where
  localPack (M : Mission) : M.Supply → Pack.LocalPack (M.value M.d) Pack.realBase

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
