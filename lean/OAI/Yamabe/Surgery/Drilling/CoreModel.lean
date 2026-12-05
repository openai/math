module
public import OAI.Yamabe.Surgery.Drilling.AnnulusGeometry
public import OAI.Yamabe.Localization.PhysicalCore
import OAI.Yamabe.Monopole.AlmostKahlerValid
import OAI.Yamabe.Manifolds.Alternating.ScalarWedge
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Gram.Basic
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.Manifolds.TorusBasic

namespace OAI

/-!
The toy geometry on a pocket. Flat metric in physical coordinates,
fixed twisted almost Kähler frame and potential, varying activation parameter. In the raw
chart we see exactly this model after scaling.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Surgery.Drilling.CoreGeometry.LocalModel
open Yamabe.Manifolds Yamabe.TorusCap Yamabe.Localization Yamabe.Localization.Holonomy Yamabe.Monopole
open Filter Topology Set
open scoped Yamabe.NormedInstances

noncomputable section

@[expose] public section

def e : Solder E4 E4 := fun _ => ContinuousLinearMap.id ℝ E4

def potentialL : E4 →L[ℝ] Alternating E4 ℝ 1 :=
  (Rn.proj 0).smulRight (Alternating.of1 (Rn.proj 1)) +
  (Rn.proj 2).smulRight (Alternating.of1 (Rn.proj 3))

def potential : Form E4 ℝ 1 := potentialL

theorem potential_apply (x : E4) (v : Fin 1 → E4) :
    potential x v = x 0 * v 0 1 + x 2 * v 0 3 := rfl

/-- Weight on the normalized transverse plane. -/
def mass (P : CornerProfile) (x : E4) : ℝ := P.weightProfile ((channels x).1 / 40)

def modelAK (P : CornerProfile) (x : E4) : TwistedAlmostKahler E4 :=
  TwistedAlmostKahler.ofFrame (e x) (mass P x) (TwistedAlmostKahler.bare e potential x)
    (TwistedAlmostKahler.weighted e potential (mass P) x)

def model (P : CornerProfile) (i : ℝ) : HybridGeometry E4 where
  g _ := Gram.std E4
  σ _ := i
  kahlerData := modelAK P

def coreModel (P : CornerProfile) (c C : ℝ) : CoreModel where
  radiusFactor := c
  regularityConstant := C
  model := model P

/-- Short scale. -/
def coreRadius (R : ℝ) : ℝ := Real.exp (-R) / 40

/-- Convert physical coordinates into the raw chart. This simple scaling
is the effect of composing the pocket chart with a local resolution. -/
def lift (R : ℝ) (x : E4) : ℂ × UnitAddCircle × UnitAddCircle :=
  (coreRadius R • (channels x).1, ((x 1 / coreRadius R : ℝ) : UnitAddCircle), ((x 3 / coreRadius R : ℝ) : UnitAddCircle))

end

public theorem kp (R : ℝ) : 0 < coreRadius R := div_pos (Real.exp_pos _) (by norm_num)

section Model

private theorem curvature (x : E4) :
    exteriorDerivative potential x = TwistedAlmostKahler.omega (e x) := by
  unfold exteriorDerivative exteriorDerivativeWithin
  rw [tangentBundle_self]
  change ContinuousAlternatingMap.alternatizeUncurryFin (diff potential x) = _
  have deriv : diff potential x = potentialL :=
    (diff_selfModel ..).trans potentialL.fderiv
  rw [deriv]
  ext v
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    TwistedAlmostKahler.omega, ContinuousAlternatingMap.add_apply, Alternating.scalarWedge_one_one, Alternating.scalarWedge_one_one]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  change v 0 0 * v 1 1 + v 0 2 * v 1 3 + -(v 1 0 * v 0 1 + v 1 2 * v 0 3) =
    (v 0 0 * v 1 1 - v 1 0 * v 0 1) + (v 0 2 * v 1 3 - v 1 2 * v 0 3)
  ring

public theorem modelPresents (P : CornerProfile) (x : E4) :
    TwistedAlmostKahler.Presents (Orientation.rn 4) (fun _ => Gram.std E4) (modelAK P) e potential x := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [tangentBundle_self]
    show SmoothAt ⊤ e x
    exact smoothAt_const
  · have hp : Smooth ⊤ potential := smooth_iff.mpr potentialL.contDiff
    unfold Bundle.forms
    rw [tangentBundle_self]
    exact hp x
  · have hm : Smooth ⊤ (mass P) :=
      smooth_iff.mpr (P.q0_smooth.comp (channels.contDiff.fst.div_const _))
    exact hm x
  · refine Eventually.of_forall fun y => ⟨
      P.q0_pos _, ⟨ContinuousLinearEquiv.refl ℝ E4, rfl⟩, ?_,
      (Gram.pull_id _).symm, curvature y, rfl⟩
    unfold Solder.orient Orientation.ofCLM e
    rw [Fredholm.LinearOrientation.cmap_id]
    exact (Fredholm.SignEquiv.eq_symm_apply _).mpr rfl

private theorem regularFamily_model (P : CornerProfile) : HybridGeometry.RegularFamily (Orientation.rn 4)
    (model P) := by
  intro i x
  refine ⟨?_,?_, fun _ => ((modelPresents P x).const i).valid⟩
  · rw [tangentBundle_self]
    refine ⟨?_, Eventually.of_forall (fun _ => IsGram.std _)⟩
    show SmoothAt ⊤ (fun _ => Gram.std E4) (i,x)
    exact smoothAt_const
  · exact smoothAt_fst

public theorem coreModel_valid (P : CornerProfile) {c C : ℝ} (hc : c ∈ Ioo 0 1) (hC : 1 ≤ C) :
    (coreModel P c C).Regular :=
  ⟨hc,hC,regularFamily_model P,fun _ _ => rfl,fun _ => rfl⟩

end Model

section Lift
venue X E4
variable {R δ : ℝ} {x : E4}

private theorem radial {x : E4} (R : ℝ) (hx : x ∈ tube 1) :
    ‖(lift R x).1‖ < coreRadius R := by
  change ‖coreRadius R • (channels x).1‖ < _
  rw [norm_smul, Real.norm_of_nonneg (kp R).le]
  exact mul_lt_of_lt_one_right (kp R) hx

public theorem lift_mem (hk : coreRadius R ≤ δ) (hx : x ∈ tube 1) :
    ‖(lift R x).1‖ < δ :=
  (radial R hx).trans_le hk

public theorem lift_smooth (R : ℝ) : Smooth ⊤ (lift R) := by
  have fst : Smooth ⊤ (fun x => coreRadius R • (channels x).1) :=
    smooth_iff.mpr (channels.contDiff.fst.const_smul _)
  have ang (i : Fin 4) : Smooth ⊤ (fun x : E4 => ((x i / coreRadius R : ℝ) : UnitAddCircle)) :=
    smooth_coe_circle.comp (smooth_iff.mpr ((Rn.proj i).contDiff.div_const _))
  exact fst.prodMk ((ang 1).prodMk (ang 3))

private theorem diff_lift (R : ℝ) (x v : E4) :
    diff (lift R) x v = (coreRadius R • (channels v).1, v 1 / coreRadius R, v 3 / coreRadius R) := by
  let L := coreRadius R • (ContinuousLinearMap.fst ℝ ℂ (ℝ × ℝ) ∘L channels.toContinuousLinearMap)
  let A (i : Fin 4) := (E4.proj i).smulRight (coreRadius R)⁻¹
  let a (i : Fin 4) := (fun t : ℝ => (t : UnitAddCircle)) ∘ (A i)
  have hL : SmoothAt 1 L x := smooth_iff.mpr L.contDiff x
  have hA (i) : SmoothAt 1 (A i) x := smooth_iff.mpr (A i).contDiff x
  have ha (i) : SmoothAt 1 (a i) x := (smooth_coe_circle _).comp (hA i)
  have da (i) : diff (a i) x = A i := by
    rw [diff_comp (smooth_coe_circle _) (hA i), diff_coe_circle, diff_selfModel, (A i).fderiv]
    rfl
  unfold lift
  simp only [div_eq_mul_inv]
  change diff (fun w => (L w, a 1 w, a 3 w)) x v = _
  rw [diff_prodMk hL ((ha 1).prodMk (ha 3)), diff_prodMk (ha 1) (ha 3),
    da, da, diff_selfModel, L.fderiv]
  rfl

private theorem diff_lift_inv (R : ℝ) (x : E4) :
    (diff (lift R) x).IsInvertible := by
  have hk := (kp R).ne'
  let f : ℂ × ℝ × ℝ → E4 := fun y =>
    channels.symm ((coreRadius R)⁻¹ • y.1, y.2.1 * coreRadius R, y.2.2 * coreRadius R)
  have hl : Function.LeftInverse f (diff (lift R) x) := by
    intro v
    rw [diff_lift]
    dsimp only [f]
    rw [inv_smul_smul₀ hk, div_mul_cancel₀ _ hk, div_mul_cancel₀ _ hk]
    exact channels.symm_apply_apply v
  have hr : Function.RightInverse f (diff (lift R) x) := by
    intro y
    rw [diff_lift]
    change (coreRadius R • (channels (f y)).1, (channels (f y)).2.1 / coreRadius R,
      (channels (f y)).2.2 / coreRadius R) = _
    rw [show channels (f y) = _ from channels.apply_symm_apply _]
    dsimp only
    rw [smul_inv_smul₀ hk, mul_div_cancel_right₀ _ hk, mul_div_cancel_right₀ _ hk]
  exact ⟨(LinearEquiv.ofBijective (diff (lift R) x).toLinearMap
    ⟨hl.injective, hr.surjective⟩).toContinuousLinearEquiv, rfl⟩

private theorem alpha (R : ℝ) (x : E4) :
    pullForm (lift R) CornerProfile.alpha x = potential x := by
  have hk := (kp R).ne'
  ext v
  change CornerProfile.alpha (lift R x) (fun i => diff (lift R) x (v i)) = _
  rw [CornerProfile.alpha_apply, diff_lift, potential_apply]
  simp only [lift, Complex.smul_re, Complex.smul_im]
  change coreRadius R * x 0 * (v 0 1 / coreRadius R) + coreRadius R * x 2 * (v 0 3 / coreRadius R) = _
  field_simp

private theorem wedge (P : CornerProfile) (R : ℝ) (hx : x ∈ tube 1) :
    Solder.pull (lift R) (P.wedge R) x = e x := by
  have hk := (kp R).ne'
  have h : ‖(lift R x).1‖ ≤ 0.4 * Real.exp (-R) := by
    refine (radial R hx).le.trans ?_
    unfold coreRadius
    linarith [Real.exp_pos (-R)]
  ext v : 1
  change P.wedge R (lift R x) (diff (lift R) x v) = v
  rw [CornerProfile.wedge_apply, P.scaledLength_core _ _ ((Complex.abs_re_le_norm _).trans h),
    P.scaledLength_core _ _ ((Complex.abs_im_le_norm _).trans h), diff_lift]
  simp only [Complex.smul_re, Complex.smul_im]
  change E4.mk (coreRadius R * v 0 / coreRadius R) (coreRadius R * (v 1 / coreRadius R))
    (coreRadius R * v 2 / coreRadius R) (coreRadius R * (v 3 / coreRadius R)) = v
  rw [mul_div_cancel_left₀ _ hk, mul_div_cancel_left₀ _ hk,
    mul_div_cancel₀ _ hk, mul_div_cancel₀ _ hk, E4.mk_coord]

private theorem weight (P : CornerProfile) (R : ℝ) (x : E4) :
    P.scaledWeight R (lift R x).1 = mass P x := by
  apply congrArg P.weightProfile
  have hn : (Real.exp (-R) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero _
  simp only [lift, coreRadius, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem liftAK
    {P : CornerProfile} {raw : ℂ × UnitAddCircle × UnitAddCircle → X} {o : Orientation X} {b : HybridGeometry X}
    (h : P.LocalModel δ R raw o b)
    (hk : coreRadius R ≤ δ) (hx : x ∈ tube 1) (sm : SmoothAt ⊤ raw (lift R x)) :
    TwistedAlmostKahler.mpull (raw ∘ lift R) b.kahlerData x = modelAK P x := by
  have nh : ∀ᶠ y in 𝓝 x, y ∈ tube 1 :=
    (isOpen_lt channels.continuous.fst.norm continuous_const).eventually_mem hx
  have hp := (h.presents _ (lift_mem hk hx)).pull
    (lift_smooth R x) (diff_lift_inv R x)
  rw [TwistedAlmostKahler.mpull_comp (sm.of_le le_top) ((lift_smooth R x).of_le le_top)]
  have hp' := hp.congr' (.refl _ _) (.refl _ _) (.refl _ _)
    (nh.mono (fun _ hx => (wedge P R hx).symm))
    (Eventually.of_forall (fun y => (alpha R y).symm))
  refine hp'.now.data.trans ?_
  let q := fun y => (TwistedAlmostKahler.mpull (lift R) (TwistedAlmostKahler.mpull raw b.kahlerData) y).q
  have hq : q =ᶠ[𝓝 x] mass P := by
    filter_upwards [nh] with y hy
    exact (h.weight _ (lift_mem hk hy)).trans (weight P R y)
  change TwistedAlmostKahler.ofPresentation e potential q x = TwistedAlmostKahler.ofPresentation e potential (mass P) x
  unfold TwistedAlmostKahler.ofPresentation TwistedAlmostKahler.weighted TwistedAlmostKahler.logDiff
  rw [diff_congr hq, hq.eq_of_nhds]

end Lift

end
end Yamabe.Surgery.Drilling.CoreGeometry.LocalModel

end OAI
