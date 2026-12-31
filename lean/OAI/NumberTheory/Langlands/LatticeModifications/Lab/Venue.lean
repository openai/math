module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabChart
public import OAI.NumberTheory.Langlands.DG.Tri

/-!
# A venue: a price chart on a stable DG category
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open DG

variable {ι : Type}

structure Venue (L : Lab ι) where
  C : DGCat
  [stable : Stable C]
  P : L.Chart C.triCat

attribute [instance] Venue.stable

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
