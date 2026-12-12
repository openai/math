module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellMore
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeCell

/-! # Cell representations for cubical diagrams -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective

instance repCellCube {ι R : Type} [LinearOrder ι] [Fintype ι] [CommRing R]
    (F : Cube ι ⥤ SchFT R) [ERep (Cube ι)] [∀ i, AGFrame (F.obj i)] :
    CellRep (Cube.cell F) where
  toIndexRep := (inferInstance : ERep (Cube ι))
  frame i := (inferInstance : AGFrame (F.obj i))

end OAI.NumberTheory.Transcendence.Effective
