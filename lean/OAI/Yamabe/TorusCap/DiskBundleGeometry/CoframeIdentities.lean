module
public import OAI.Yamabe.TorusCap.DiskBundleCoframeData
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.RadialIdentities
import OAI.Yamabe.TorusCap.HexagonalCertificate
import OAI.Yamabe.TorusCap.Hexagonal.Identities
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.TorusFlat

namespace OAI

/-!
Collar transition formula for the cigar coframe.
-/

set_option autoImplicit false
noncomputable section
namespace Yamabe.TorusCap.DiskBundleGeometry
open DiskBundle Manifolds Filter Set
open scoped Real Topology

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Fredholm Monopole
private abbrev Z := ℝ × Tor3
private abbrev oZ := Orientation.prod Orientation.real threeTorusOrientation

private def k (p : Slope) (z : Z) : SO4 := shift p (z.2 1)

section Transition

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {θ : Solder X E4} {f : Z → X} {s : Set Z} {p : Slope} {z : Z}

private lemma metric_eq
    (h : Solder.pullWithin f s θ z = Solder.rotate (k p) Hexagonal.frame z) :
    Riemannian.pullWithin f s θ.metric z = Solder.metric Hexagonal.frame z := by
  change (Gram.std E4).pull (Solder.pullWithin f s θ z) = _
  rw [h]
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  exact (SO4.val (k p z)).inner_map_map (Hexagonal.frame z u) (Hexagonal.frame z v)

private lemma pos_diff {o : LinearOrientation E}
    (h : Solder.pullWithin f s θ z = Solder.rotate (k p) Hexagonal.frame z)
    (hp : o.Pos (LinearOrientation.coordinateOrientation 4) (θ (f z))) :
    (oZ z).Pos o (diffWithin f s z) := by
  have hr : (LinearOrientation.coordinateOrientation 4).Pos (LinearOrientation.coordinateOrientation 4) (SO4.mat (k p z)) :=
    LinearOrientation.pos_iff_det_pos.mpr (SO4.det_pos _)
  refine LinearOrientation.Pos.of_comp_left ?_ hp
  change (oZ z).Pos _ (Solder.pullWithin f s θ z)
  rw [h]
  exact hr.comp (Hexagonal.geometry.frame_pos z)

end Transition

private lemma cert_coframe (p) : FlatFrame orient (coframe p) :=
  .of_pos (tangentBundle_flat DiskBundle) (radial_identities.sm_coframe p) (radial_identities.coframe_pos p)

private lemma cert_ambient (p) : FlatFrame orientAmbient (ambient p) :=
  .of_pos (tangentBundle_flat _) (radial_identities.sm_ambient p) (radial_identities.ambient_pos p)

private lemma collar_formula (p) {z} (hz : 3/5 ≤ (reverseRadius z).1) (v : TangentFiber Z) :
    ambient p (markedPolar p (reverseRadius z)) (markedPolarTan p (reverseRadius z) (-v.1, v.2)) =
      Solder.rotate (k p) Hexagonal.frame z v := by
  rw [coordinate_identities.shift_cyl _ _ hz]
  dsimp only
  rw [neg_neg]
  rfl

private lemma pull_collar (p) {z} (hz : 3/5 ≤ (reverseRadius z).1) :
    Solder.pull (markedPolar p ∘ reverseRadius) (ambient p) z = Solder.rotate (k p) Hexagonal.frame z := by
  refine ContinuousLinearMap.ext fun v => ?_
  change ambient p _ (diff (markedPolar p ∘ reverseRadius) z v) = _
  rw [diff_comp (tube_identities.sm_cyl p).smoothAt tube_identities.sm_revR.smoothAt, ContinuousLinearMap.comp_apply,
    tube_identities.diff_revR, tube_identities.diff_cyl]
  exact collar_formula p hz v

private lemma pull_tube {p z} (hz : z ∈ (tube p).domain) :
    Solder.pullWithin (tube p) (tube p).domain (coframe p) z =
      Solder.rotate (k p) Hexagonal.frame z := by
  refine ContinuousLinearMap.ext fun v => ?_
  change ambient p (val (tube p z)) (diffWithin (tube p) _ z v) = _
  rw [val_tube hz, tube_identities.diffWithin_tube hz]
  exact collar_formula p (le_trans (by norm_num) (tube_r_mem hz).1.le) v

private lemma smooth_rot01SO {n} : Smooth n rot01SO := by
  rw [SO4.smooth_iff]
  simp only [coordinate_identities.mat_rot01SO]
  exact radial_identities.sm_rot01

public theorem coframe_identities : CoframeIdentities where
  sm_rot01SO := smooth_rot01SO
  sm_rot12SO := by
    intro n
    rw [SO4.smooth_iff]
    simp only [coordinate_identities.mat_rot12SO]
    exact radial_identities.sm_rot12
  sm_shift p := (SmoothGroup.smooth_mul.of_le le_top).comp (smooth_rot01SO.prodMk smooth_const)
  orient_coframe p := (cert_coframe p).orient
  goodVB p := (cert_coframe p).goodVB
  good p := (cert_coframe p).good
  metric p := (cert_coframe p).metric
  orient_ambient p := (cert_ambient p).orient
  goodVB_ambient p := (cert_ambient p).goodVB
  good_ambient p := (cert_ambient p).good
  metric_ambient p := (cert_ambient p).metric
  pull_val p := by
    funext w
    change (ambient p (val w)).comp (diff val w) = _
    rw [diff_val]
    rfl
  pull_tube := pull_tube
  metric_tube hz := metric_eq (pull_tube hz)
  tube_pos p := fun _ hz => pos_diff (pull_tube hz) (radial_identities.coframe_pos p _)
  pull_collar := pull_collar
  metric_collar p _ hz := metric_eq (pull_collar p hz)
  collar_pos p _ hz := pos_diff (pull_collar p hz) (radial_identities.ambient_pos p _)

end Yamabe.TorusCap.DiskBundleGeometry

end
end OAI

namespace OAI

namespace Yamabe.TorusCap

public theorem coframe_identities : CoframeIdentities := DiskBundleGeometry.coframe_identities

end Yamabe.TorusCap

end OAI
