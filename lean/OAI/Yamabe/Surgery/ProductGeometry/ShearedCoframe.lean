module

public import OAI.Yamabe.Surgery.ProductGeometry.ShearDrift
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCornerProfileData
public import OAI.Yamabe.Surgery.CoframeFamily
public import OAI.Yamabe.Surgery.CoframePairIdentities

namespace OAI

/-!
# AK recipe on a sheared collar

Given a smooth seam shear with angle a, we want to correct to
the shear-pullback geometry at momentum zero, but keep the
original product form at large absolute momentum. We will do this
using a momentum warp f.

Here we define the two surface calibration factors and give pointwise results.
-/

@[expose] public section

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.Shear
open Manifolds Filter Topology
open scoped Yamabe.NormedInstances ContDiff
set_option maxSynthPendingDepth 8

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Plane]
variable (w : X → Alternating Plane ℝ 2) (a : X → UnitAddCircle)
variable (data : X → SurfaceCalibration Plane) (s : ℝ) (f : ℝ → ℝ) (z : Collar X)

def dp : Alternating Four ℝ 1 := Cyl.dp.pull (.fst ℝ _ _)
def dt : Alternating Four ℝ 1 := Cyl.dt.pull (.fst ℝ _ _)
def dA : Alternating Four ℝ 1 := Alternating.of1 (da a z)

/-- Corrected normal projection. -/
def proj : Four →L[ℝ] Plane := tilt a (deriv f z.1.1) z

/-- Corrected normal angle form. -/
def δ : Alternating Four ℝ 1 := dt + deriv f z.1.1 • dA a z

def potential : Alternating Four ℝ 1 := z.1.1 • dt + f z.1.1 • dA a z

def frame : Alternating Four ℂ 1 :=
  (Profile.frame (ToricCorner.ExceptionalProfile.U s) z.1.1).pull (proj a f z)

/-- Correction to weighted torsion, relative to the pin recipe. -/
def torsion : Alternating Four ℂ 2 :=
  let p := z.1.1
  let e := frame a s f z
  Complex.I • ((deriv (deriv f) p / ToricCorner.ExceptionalProfile.U s p) • complex (rePart e ⋏ᵣ dA a z)
    + (f p - p * deriv f p) • (dA a z ⋏ᵣ e))

def normal : SurfaceCalibration Four :=
  SurfaceCalibration.ofFrame (frame a s f z) (pinchedCollar s z.1.1).weight
    ((pinchedCollar s z.1.1).logDerivative.pull (proj a f z)) (torsion a s f z)

def across : SurfaceCalibration Four :=
  SurfaceCalibration.pullField (drift w a f) data z

def patch : SignedCalibration Four :=
  SurfaceCalibration.pair (normal a s f z) (across w a data f z)

lemma g_normal :
    (normal a s f z).metric = (pinchedCollar s z.1.1).metric.pull (proj a f z) := rfl

lemma l_normal :
    (normal a s f z).logDerivative = (pinchedCollar s z.1.1).logDerivative.pull (proj a f z) := rfl

lemma area_normal :
    (normal a s f z).area = (pinchedCollar s z.1.1).area.pull (proj a f z) :=
  (pull_complexArea _ _).symm

lemma rep_normal : (normal a s f z).Representable := SurfaceCalibration.rep_ofFrame ..

lemma g_patch : (patch w a data s f z).metric =
    (pinchedCollar s z.1.1).metric.pull (proj a f z) +
      driftMetric w a (fun x => (data x).metric) f z :=
  congrArg₂ (· + ·) (g_normal ..) rfl

lemma q_patch : (patch w a data s f z).weight =
    (pinchedCollar s z.1.1).weight * (data (drift w a f z)).weight := rfl

lemma proj_dp : Cyl.dp.pull (proj a f z) = dp := by
  ext v
  change (tilt a (deriv f z.1.1) z (v 0)).1 = (v 0).1.1
  rw [tilt_apply]

lemma proj_dt : Cyl.dt.pull (proj a f z) = δ a f z := by
  ext v
  exact congrArg Prod.snd (tilt_apply a (deriv f z.1.1) z (v 0))

def size (s p : ℝ) := Real.sqrt (ToricCorner.ExceptionalProfile.U s p)

lemma frame_eq :
    frame a s f z = complexPair (size s z.1.1 • dp) ((size s z.1.1)⁻¹ • δ a f z) := by
  rw [frame, Profile.frame, pull_complexPair, Alternating.pull_smul, Alternating.pull_smul, proj_dp, proj_dt]
  rfl

lemma l_normal_eq :
    (normal a s f z).logDerivative = Profile.logSlope (ToricCorner.ExceptionalProfile.U s) z.1.1 • dp := by
  rw [l_normal, pinchedCollar, profile, SurfaceCalibration.l_ofFrame, Alternating.pull_smul, proj_dp]

lemma area_normal_eq (h : (pinchedCollar s z.1.1).area = Cyl.area) :
    (normal a s f z).area = dp ⋏ᵣ δ a f z := by
  rw [area_normal, h, Cyl.area, Alternating.pull_scalarWedge, proj_dp, proj_dt]

private lemma eval₂ (b : Alternating Plane ℝ 2) (u : Fin 2 → Plane) :
    b u = b ![u 0,u 1] :=
  congrArg b (by funext i; fin_cases i <;> rfl)

variable {w a data s f z}

lemma area_patch (hd : DriftBounds w a f z)
    (hn : (pinchedCollar s z.1.1).area = Cyl.area)
    (hc : ∀ u v, Cyl.area ![u,v] = det u v)
    (ht : (data (drift w a f z)).area = w (drift w a f z)) :
    (patch w a data s f z).area = productArea Cyl.area (w z.2) := by
  rw [patch, SurfaceCalibration.area_pair, area_normal, hn, across, SurfaceCalibration.pullField, SurfaceCalibration.area_pull, ht]
  ext v
  rw [productArea_apply]
  change Cyl.area (fun i => proj a f z (v i)) +
    w (drift w a f z) (fun i => diff (drift w a f) z (v i)) = _
  conv =>
    lhs; lhs; rw [eval₂, hc]
  conv =>
    rhs; lhs; rw [eval₂, hc]
  rw [eval₂ (w (drift w a f z)), eval₂ (w z.2)]
  exact hd.area _ _

/-!
## Exact agreement when the warp is linear
-/

private lemma normal_linear (hb : deriv (deriv f) z.1.1 = 0)
    (hc : f z.1.1 = z.1.1 * deriv f z.1.1) :
    normal a s f z = SurfaceCalibration.pull (proj a f z) (pinchedCollar s z.1.1) := by
  have ht : torsion a s f z = 0 := by simp [torsion, hb, hc]
  rw [normal, ht]
  conv =>
    rhs
    rw [pinchedCollar, profile, SurfaceCalibration.pull_ofFrame, Alternating.pull_zero]
  rfl

variable [RegularModel X ⊤]

lemma patch_outside (h : f =ᶠ[𝓝 z.1.1] fun _ => 0) :
    patch w a data s f z = SurfaceCalibration.prod (pinchedCollar s z.1.1) (data z.2) := by
  have hd : deriv f z.1.1 = 0 := h.deriv_eq.trans (by simp)
  have hd' : deriv (deriv f) z.1.1 = 0 := h.deriv.deriv_eq.trans (by simp)
  have hp : proj a f z = ContinuousLinearMap.fst ℝ _ _ := by
    apply ContinuousLinearMap.ext
    intro v
    rw [proj, tilt_apply, hd, zero_mul, add_zero]; rfl
  have he : drift w a f =ᶠ[𝓝 z] Prod.snd := by
    filter_upwards [continuousAt_fst.fst.eventually h] with y hy
    change f y.1.1 = 0 at hy
    rw [drift, Function.comp_apply, probe, hy, hflow, flow_zero]
  rw [patch, normal_linear hd' (h.eq_of_nhds.trans (by simp [hd])), hp,
    across, SurfaceCalibration.pullField, diff_congr he, diff_prod2, he.eq_of_nhds]
  rfl

lemma patch_inside (h : f =ᶠ[𝓝 z.1.1] id)
    (hs : SmoothAt ⊤ (shear w a) z)
    (ht : diff (fun z : Collar X => (z.1.1,z.1.2 + a z.2)) z = tilt a 1 z) :
    patch w a data s f z = SignedCalibration.pullField (shear w a)
      (fun y => SurfaceCalibration.prod (pinchedCollar s y.1.1) (data y.2)) z := by
  have hd : deriv f z.1.1 = 1 := h.deriv_eq.trans (by simp)
  have hd' : deriv (deriv f) z.1.1 = 0 := h.deriv.deriv_eq.trans (by simp)
  have he : drift w a f =ᶠ[𝓝 z] Prod.snd ∘ shear w a := by
    filter_upwards [continuousAt_fst.fst.eventually h] with y hy
    rw [drift, Function.comp_apply, probe, hy]
    rfl
  have hp : proj a f z = diff (Prod.fst ∘ shear w a) z := by rw [proj, hd, ← ht]; rfl
  have ds : diff (shear w a) z = (proj a f z).prod (diff (drift w a f) z) := by
    rw [hp, diff_congr he]
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.prod_apply, df_chain smoothAt_fst hs, df_chain smoothAt_snd hs,
      diff_prod1, diff_prod2]
    rfl
  rw [SignedCalibration.pullField, ds, SurfaceCalibration.pull_prod, patch,
    normal_linear hd' (h.eq_of_nhds.trans (by simp [hd])),
    across, SurfaceCalibration.pullField, he.eq_of_nhds]
  rfl

end Yamabe.Surgery.ProductGeometry.Shear

end

end

end OAI
