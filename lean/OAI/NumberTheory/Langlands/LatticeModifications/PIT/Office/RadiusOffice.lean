module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader.Radius
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office.SightCosts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun.FireGlimmer

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office

variable {I D : Type} {M : Machine I} {U : UFrame I} {o : Office M D}
    (s : o.toViewer.Sight U)

include s

variable [Serre.Available.{0}]

lemma sight : (o.reader U).Sight U :=
  fun _ _ k => len_le_of_small s k

lemma visible {c : Sun M} {δ : ℝ} (v : c.Visible o.toViewer U δ)
    (d : 0 ≤ δ) : (o.reader U).Visible U c δ :=
  fun _ _ k => defect_le_of_visible s k v d _ (.of_forall fun _ => c.map_glimmer ..)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office
