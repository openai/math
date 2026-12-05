module

public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceScalar
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceConvertedData
public import OAI.Yamabe.Surgery.CoframeFamily
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-! Validity and matching of the profiles. -/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry

open Manifolds Filter Topology

/-- Local validity criterion for a torsion-free weighted collar `profile`. -/
structure Profile.Valid (U V : ℝ → ℝ) (p : ℝ) : Prop where
  saU : SmoothAt ⊤ U p
  saV : SmoothAt ⊤ V p
  pos : 0 < U p
  deriv : ∀ᶠ r in 𝓝 p, HasDerivAt V (r * U r) r

end Yamabe.Surgery.ProductGeometry

namespace Yamabe.Surgery.ProductGeometry.SurfaceCoframes

open Manifolds Filter Topology

variable {U V U' V' : ℝ → ℝ} {p c s : ℝ}

theorem profile_congr (hU : U =ᶠ[𝓝 p] U') (hV : V p = V' p) :
    profile U V p = profile U' V' p := by
  unfold profile Profile.frame Profile.q Profile.logSlope
  rw [hU.eq_of_nhds, hV, hU.deriv_eq]

theorem hyper_ok (h : 0 < p^2 + c^2) : Profile.Valid (hyperU c) (hyperV c) p := by
  have hn : {q : ℝ | 0 < q^2 + c^2} ∈ 𝓝 p :=
    ((continuousAt_id.pow 2).add continuousAt_const).eventually (lt_mem_nhds h)
  exact {
    saU := SmoothAt.of_contDiffOn (fun _ hq =>
      (((contDiffAt_id.pow 2).add contDiffAt_const).inv (ne_of_gt hq)).contDiffWithinAt) hn
    saV := SmoothAt.of_contDiffOn (fun _ hq => (hyperV_contDiffAt hq).contDiffWithinAt) hn
    pos := inv_pos.mpr h
    deriv := mem_of_superset hn (fun _ hq => hyperV_deriv hq)
  }

theorem hyper_frame (c p : ℝ) :
    Profile.frame (hyperU c) p =
    complexPair ((hyperH c p)⁻¹ • Cyl.dp) (hyperH c p • Cyl.dt) := by
  rw [Profile.frame, sqrt_hyperU, inv_inv]

theorem profile_hyper (h : 0 < p^2 + c^2) :
    profile (hyperU c) (hyperV c) p = hyper c p := by
  rw [profile, hyper_q h, hyper_slope h, zero_smul, hyper_frame, hyper]

theorem pinchedCollar_ok (hs : 0 < s) : Profile.Valid (ToricCorner.ExceptionalProfile.U s)
    (ToricCorner.ExceptionalProfile.V s) p where
  saU := SmoothAt.of_contDiffOn (fun q _ =>
    ((pinchedCollarU_contDiffAt (p := q) hs).comp q
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt) univ_mem
  saV := SmoothAt.of_contDiffOn (fun q _ =>
    ((pinchedCollarV_contDiffAt (p := q) hs).comp q
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt) univ_mem
  pos := ToricCorner.ExceptionalProfile.U_pos hs p
  deriv := Eventually.of_forall (ToricCorner.ExceptionalProfile.V_hasDerivAt hs)

theorem pinchedCollar_cusp (hs : 0 < s) (hp : s < |p|) :
    pinchedCollar s p = cusp p := by
  refine Eq.trans (profile_congr ?_ ?_) (profile_hyper (sq_pos_add (abs_pos.mp (hs.trans hp))))
  · filter_upwards [continuousAt_id.abs.eventually (lt_mem_nhds hp)] with q hq
    change s < |q| at hq
    rw [ToricCorner.ExceptionalProfile.U_tail hs (le_of_lt hq), hyperU_zero]
  · rw [ToricCorner.ExceptionalProfile.V_tail hs hp.le, hyperV_zero]

theorem pinchedCollar_q (hs : 0 < s) :
    (pinchedCollar s p).weight = ToricCorner.ExceptionalProfile.weight (p/s) :=
  (ToricCorner.ExceptionalProfile.weight_scale hs p).symm

private theorem ev_open (hp : 0 < s ∨ p ≠ 0) :
    {z : ℝ×ℝ | 0 < z.1 ∨ z.2 ≠ 0} ∈ 𝓝 (s,p) :=
  ((isOpen_lt continuous_const continuous_fst).union
    (isOpen_ne_fun continuous_snd continuous_const)).mem_nhds hp

theorem smoothAt_U (hp : 0 < s ∨ p ≠ 0) :
    SmoothAt ⊤ (Function.uncurry Converted.U) (s,p) :=
  SmoothAt.of_contDiffOn (fun _ hz => (U_contDiffAt hz).contDiffWithinAt) (ev_open hp)

theorem smoothAt_V (hp : 0 < s ∨ p ≠ 0) :
    SmoothAt ⊤ (Function.uncurry Converted.V) (s,p) :=
  SmoothAt.of_contDiffOn (fun _ hz => (V_contDiffAt hz).contDiffWithinAt) (ev_open hp)

theorem converted_ok (hs : s ≤ convertWidth) (hp : 0 < s ∨ p ≠ 0) :
    Profile.Valid (Converted.U s) (Converted.V s) p where
  saU := (smoothAt_U hp).comp (smoothAt_const.prodMk smoothAt_id)
  saV := (smoothAt_V hp).comp (smoothAt_const.prodMk smoothAt_id)
  pos := U_pos hs hp
  deriv := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually (ev_open hp)]
      with q hq
    exact V_deriv hq

theorem converted_hyper (hs : s ≤ convertWidth) (hp : 2*convertWidth ≤ |p|) :
    converted s p = hyper Klein.C p :=
  (profile_congr (U_hyper_ev hs hp) (V_hyper hs hp)).trans
    (profile_hyper (sq_pos_add (abs_pos.mp ((mul_pos zero_lt_two width_pos).trans_le hp))))

theorem converted_pinchedCollar (hs : 0 < s) (hp : |p| ≤ convertWidth) :
    converted s p = pinchedCollar s p :=
  profile_congr (U_pinchedCollar_ev hs hp) (V_pinchedCollar hs hp)

theorem converted_static (hs : s < |p|) :
    converted s p = converted 0 p :=
  profile_congr (U_static_ev hs) (V_static hs)

theorem converted_cusp (hs : s < |p|) (hne : p ≠ 0) (hp : |p| ≤ convertWidth) :
    converted s p = cusp p :=
  (profile_congr (U_cusp_ev hs hp) (V_cusp hs.le hp)).trans
    (profile_hyper (sq_pos_add hne))

end Yamabe.Surgery.ProductGeometry.SurfaceCoframes

end

end

end OAI
