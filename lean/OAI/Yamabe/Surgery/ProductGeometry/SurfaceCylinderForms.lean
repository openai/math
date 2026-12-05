module

public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCylinder
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Alternating.ScalarWedge

namespace OAI

/-!
Exterior calculus for momentum-dependent 1-forms on the cylinder.
Its default tangent frames are locally the identity.
-/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry.SurfaceCoframes

open Manifolds Filter Topology

local notation "B" => ℝ × ℝ

theorem frame_one (x : Cyl) :
    ∀ᶠ y in 𝓝 x, (tangentBundle Cyl).frame x y = 1 := by
  have hn : ∀ᶠ y in 𝓝 x, ‖y.2 - x.2‖ < 1/2 :=
    (continuousAt_snd.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [hn] with y hy
  let a : B := (0, circleLog (y.2 - x.2))
  have e : coord x =ᶠ[𝓝 y] (fun v : B => v+a) ∘ coord y := by
    filter_upwards [((continuousAt_snd.sub continuousAt_const).norm.add
        continuousAt_const).eventually
      (gt_mem_nhds (show ‖y.2 - y.2‖ + ‖y.2 - x.2‖ < 1/2 by simpa using hy))]
      with z hz
    refine Prod.ext (add_zero _).symm ?_
    change circleLog (z.2 - x.2) = circleLog (z.2 - y.2) + circleLog (y.2 - x.2)
    change ‖z.2-y.2‖ + ‖y.2-x.2‖ < 1/2 at hz
    rw [← circleLog_add hz, sub_add_sub_cancel]

  have d : diff (coord x) y = ContinuousLinearMap.id ℝ (B) := by
    have sa : SmoothAt 1 (fun v : B => v+a) (coord y y) :=
      SmoothAt.of_contDiff (contDiff_id.add contDiff_const)
    rw [diff_congr e, diff_comp sa (smoothAt_coord_self y), diff_coord_self, diff_selfModel,
      fderiv_add_const, fderiv_fun_id]
    rfl
  simp only [tangentBundle]
  split
  · rename_i hi
    have eq : hi.choose = 1 := by
      refine DFunLike.ext _ _ (fun v => ?_)
      exact DFunLike.congr_fun (hi.choose_spec.trans d) v
    rw [eq]; rfl
  · rfl

variable {x : Cyl} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem va_cyl {w : Form Cyl F 1} (h : SmoothAt ⊤ w x) :
    ((1 : VectorBundle Cyl F).forms 1).SmoothSectionAt ⊤ w x := by
  apply h.congr_of_eventuallyEq
  filter_upwards [frame_one x] with y hy
  simp only [Bundle.forms, Bundle.alternatingTensors, hy]
  rfl

theorem dr_cyl {w : ℝ → Alternating (B) F 1} {v : Alternating (B) F 1}
    (h : SmoothAt 1 w x.1) (hd : HasDerivAt w v x.1) :
    exteriorDerivative (fun y : Cyl => w y.1) x = Alternating.scalarWedge Cyl.dp v := by
  have e : (fun y : Cyl => Alternating.pull ((tangentBundle Cyl).frame x y).toContinuousLinearMap (w y.1))
      =ᶠ[𝓝 x] w ∘ Prod.fst := by
    filter_upwards [frame_one x] with y hy
    rw [hy]; rfl

  unfold exteriorDerivative exteriorDerivativeWithin
  rw [← diff, diff_congr e, diff_comp h smoothAt_id.fst, diff_prod1, diff_selfModel,
    hd.hasFDerivAt.fderiv]
  ext z
  rw [Alternating.scalarWedge_one_one, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two]
  simp [Cyl.dp, sub_eq_add_neg]
  rw [show Fin.tail z = fun _ => z 1 by funext i; fin_cases i; rfl,
    show Fin.removeNth 1 z = fun _ => z 0 by funext i; fin_cases i; rfl]

private theorem dr_const (a : Alternating (B) F 1) (x : Cyl) :
    exteriorDerivative (fun _ : Cyl => a) x = 0 := by
  simpa using dr_cyl (x := x) (w := fun _ => a) smoothAt_const (hasDerivAt_const _ _)

theorem vsm_dp : ((1 : VectorBundle Cyl ℝ).forms 1).SmoothSection ⊤ (fun _ => Cyl.dp) :=
  fun _ => va_cyl smoothAt_const

theorem vsm_dt : ((1 : VectorBundle Cyl ℝ).forms 1).SmoothSection ⊤ (fun _ => Cyl.dt) :=
  fun _ => va_cyl smoothAt_const

theorem dr_dp (x : Cyl) : exteriorDerivative (fun _ : Cyl => Cyl.dp) x = 0 :=
  dr_const _ _

theorem dr_dt (x : Cyl) : exteriorDerivative (fun _ : Cyl => Cyl.dt) x = 0 :=
  dr_const _ _

end Yamabe.Surgery.ProductGeometry.SurfaceCoframes

end

end

end OAI
