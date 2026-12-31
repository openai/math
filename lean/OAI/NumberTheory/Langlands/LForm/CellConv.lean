module

public import OAI.NumberTheory.Langlands.CTensor
public import OAI.NumberTheory.Langlands.SingularAPI
import OAI.NumberTheory.Langlands.BLDisplacement
import OAI.Geometry.Langlands.DisplacementConv

/-!
# Convolution for cells on scalar formal bundles
-/

public section

namespace OAI.NumberTheory.Langlands.LForm

open CategoryTheory.Langlands Geometry.Langlands

universe u
open _root_.MeasureTheory

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {P Q : FG C} {L : LForm P} {M : LForm Q} {X Y : FB C}

theorem Chart.displacement_embed (a : L.Chart X) (x y : BL X) :
    displacement (a.embed x) (a.embed y) = displacement x y :=
  displacement_of_gap fun t => by rw [← a.embed_shift, a.gap_embed]

variable [LocalCore C] [SemTensor C] [TailTensor C]

theorem Chart.embed_tensor (a : L.Chart X) (b : M.Chart Y) (x : BL X) (y : BL Y) :
    (a.tensor b).embed (x.tensor y) = (a.embed x).tensor (b.embed y) :=
  EBT.Cell.ext (by rw [Cell.val_tensor, val_embed, val_embed, val_embed,
    CForm.tensor_mk, a.put_tensor])

variable [Subsingleton (Eval C)] [BFSingAPI C]

theorem Cell.displacement_tensor (x x' : L.Cell) (y y' : M.Cell) :
    displacement (x.tensor y) (x'.tensor y') =
      displacement x x' ∗ displacement y y' := by
  apply displacement_mul_of_dense (Cell.continuous_tensor continuous_fst continuous_snd)
    L.chart.dense_embed M.chart.dense_embed
  intro a b c d
  rw [← Chart.embed_tensor, ← Chart.embed_tensor, Chart.displacement_embed,
    Chart.displacement_embed, Chart.displacement_embed, BL.displacement_tensor]

end OAI.NumberTheory.Langlands.LForm
