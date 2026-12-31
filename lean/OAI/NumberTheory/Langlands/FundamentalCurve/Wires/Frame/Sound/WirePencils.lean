module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Screen.Display.DisplayPencils
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.FrameScreen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Pencil rules via rank realization -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Sound

open scoped Ac
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P} {f : W.Frame d}
variable [W.Laws] (h : f.Sound)
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable (F : TFun W.C D)
variable (rk : ∀ {X} (x : Mor X X), W.score.rank x = (len D).rk (F.map x))
include h rk

theorem display : f.screen.Display F := by
  have sz (X) : W.size X = len D (F X) := by
    rw [← W.rank_aid,rk,AF.map_aid,Length.rk_aid]
  refine { h with pos := fun u => (word_pos u).trans_eq (sz _), detect := ?_ }
  intro u x iso
  have full : W.score.rank x = W.size u.obj := by
    rw [rk, (len D).rk_monic iso.monic, sz]
  obtain ⟨e,rfl⟩ := W.rank_full full full
  exact e.hom_isIso

theorem pencils [TensorMeasured D] [HaveDiffuse] : d.Pencils :=
  (h.display F rk).pencils
