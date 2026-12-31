module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Imprint
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TailTensorExact

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place

open scoped Ac
set_option autoImplicit false

theorem padded [Wires.ExtensionKit.{0,0}]
    {B : Backdrop} (d : Podium B) {X : B.N} (Y : B.N) {w : ℝ} (x : Sb (win w (d.cast X))) :
    let i := x.incl ▷ₐ win w (d.cast Y) ≫ₐ (win w).map (d.cast.mul X Y).hom
    i.Monic ∧ d.pad Y x = i.range := by
  dsimp
  refine ⟨(monic_tensor_win _ (killed_win ..) x.incl_monic).seq ?_,?_⟩
  · exact ((win w).map_isIso (d.cast.mul X Y).hom_isIso).monic
  · rw [Podium.pad,Sb.tensor_top,Mor.range_seq]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
