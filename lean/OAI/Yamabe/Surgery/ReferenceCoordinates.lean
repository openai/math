module

public import OAI.Yamabe.Surgery.ReferenceCoordinatesData
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Rectangular coordinates identify an exceptional chart with the double corner used for drilling. -/

namespace OAI

set_option autoImplicit false

namespace Yamabe.Surgery.ReferenceConstruction

open Manifolds Filter Function CornerCoord

private noncomputable def unCorner (z : CornerCoord) : AmbientCapPoint :=
  (⟨z.1.1, z.2.1⟩, z.1.2, z.2.2)

public theorem localDiffeomorphismAt_rectangularCoordinates {z} :
    LocalDiffeomorphismAt ⊤ rectangularCoordinates z := by
  have split : SmoothAt ⊤
      (fun z : AmbientCapPoint => (z.1.re, z.1.im)) z :=
    (Smooth.of_contDiff Complex.equivRealProdCLM.contDiff).comp_smoothAt smoothAt_fst
  refine ⟨unCorner, ?_, ?_, .of_forall (fun _ => rfl), .of_forall (fun _ => rfl)⟩
  · exact (split.fst.prodMk smoothAt_snd.fst).prodMk (split.snd.prodMk smoothAt_snd.snd)
  · have join : SmoothAt ⊤
        (fun z : CornerCoord => (⟨z.1.1, z.2.1⟩ : ℂ)) (rectangularCoordinates z) :=
      (Smooth.of_contDiff Complex.equivRealProdCLM.symm.contDiff).comp_smoothAt
        (smoothAt_fst.fst.prodMk smoothAt_snd.fst)
    exact join.prodMk (smoothAt_fst.snd.prodMk smoothAt_snd.snd)

public theorem in_box {r : ℝ} {z : AmbientCapPoint} (hz : ‖z.1‖ < r) :
    rectangularCoordinates z ∈ box r :=
  ⟨(Complex.abs_re_le_norm _).trans_lt hz,
    (Complex.abs_im_le_norm _).trans_lt hz⟩

end Yamabe.Surgery.ReferenceConstruction

namespace Yamabe.Surgery

open ReferenceConstruction Manifolds Function

public theorem ExceptionalChart.cornerChart {X : Type} [TopologicalSpace X] [Space X]
    (e : ExceptionalChart X) : Drilling.DoubleCornerChart e.width e.raw where
  pos := e.pos
  fiber v w hv hw := by
    have left : LeftInverse unCorner rectangularCoordinates := fun _ => rfl
    exact (e.fiber (in_box hv) (in_box hw)).trans
      (or_congr left.injective.eq_iff (left.injective.eq_iff (a := v) (b := Drilling.deck w)))
  la _ hw := (e.la (in_box hw)).comp localDiffeomorphismAt_rectangularCoordinates

end Yamabe.Surgery

end OAI
