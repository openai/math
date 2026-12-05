module

public import OAI.Yamabe.Monopole.DefectCurrent
public import OAI.Yamabe.Monopole.AlmostKahlerAdaptedDef
public import OAI.Yamabe.Monopole.ChiralAction
import OAI.Yamabe.Monopole.AlmostKahlerCombined
import OAI.Yamabe.Monopole.AlmostKahlerAdapted
public import OAI.Yamabe.Monopole.AdaptedFrameIdentities
import OAI.Yamabe.Monopole.FrameCovariance
import OAI.Yamabe.Monopole.DefectFlat
import OAI.Yamabe.Monopole.AlmostKahlerValid
import OAI.Yamabe.Monopole.SpinCorrection
import OAI.Yamabe.Monopole.CurvaturePrescription
import OAI.Yamabe.Monopole.OrbitDistances
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Monopole.KineticEnergy
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Manifolds.Solder.Pullback
import OAI.Yamabe.Monopole.DualityActionLaws
import OAI.Yamabe.Dirac.SymbolAlgebra

namespace OAI

/-!
Intrinsic pointwise currents in arbitrary chosen adapted frame.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity
open Manifolds
open scoped NormedInstances
open Complex (I)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4}

abbrev chosen (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) : SpinGaugeGroup :=
  SpinGaugeGroup.split (a.adapt θ)

def raw (φ : Spinor → ℂ) (b : Spinor → Spinor →L[ℝ] ℝ)
    (a : TwistedAlmostKahler E) (h : ℝ) (θ : E →L[ℝ] E4)
    (v : Spinor) (n : E →L[ℝ] Spinor) : Alternating E ℝ 3 × Alternating E ℝ 3 :=
  let g := chosen a θ
  let e := TwistedAlmostKahler.inFrame θ (SpinGaugeGroup.rot g)
  let v' := SpinGaugeGroup.pos g⁻¹ v
  let U := Alternating.of1 ((SpinGaugeGroup.pos g⁻¹).toContinuousLinearMap ∘L n)
  (curr₁ φ (TwistedAlmostKahler.omega e) (h • TwistedAlmostKahler.beta e) v' U, curr₂ b (TwistedAlmostKahler.omega e) v' U)

lemma compatible_smul {f : Spinor → Spinor} {W W' : Alternating E ℝ 2} {H H' : Alternating E ℂ 2}
    (hc : Compatible f W W' H H') (h : ℝ) :
    Compatible f W W' (h • H) (h • H') := by
  obtain ⟨z,g,hc⟩ := hc
  refine ⟨z,g,?_⟩
  rcases hc with ⟨hw,hh,hf⟩ | ⟨hw,hh,hf⟩
  · exact .inl ⟨hw, fun p => by simp [hh, mul_left_comm], hf⟩
  · exact .inr ⟨hw, fun p => by simp [hh, mul_left_comm], hf⟩

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma compatible_chosen (ha : a.Regular θ) {g : SpinGaugeGroup}
    (hg : a.Adapted θ (SpinGaugeGroup.rot g)) :
    let e := TwistedAlmostKahler.inFrame θ (SpinGaugeGroup.rot g)
    let e' := TwistedAlmostKahler.inFrame θ (SpinGaugeGroup.rot (chosen a θ))
    Compatible (SpinGaugeGroup.pos ((chosen a θ)⁻¹ * g))
      (TwistedAlmostKahler.omega e) (TwistedAlmostKahler.omega e') (TwistedAlmostKahler.beta e) (TwistedAlmostKahler.beta e') := by
  dsimp only
  have hs : a.Adapted θ (SpinGaugeGroup.rot (chosen a θ)) := by
    rw [chosen, SpinGaugeGroup.rot_split]
    exact ha.adapted
  obtain ⟨z,k,h⟩ := ha.transition hg hs
  refine ⟨z,k,?_⟩
  simp only [Spinor.gaugeLift_eq, ← Circle.coe_inv_eq_conj z, Circle.coe_inv, inv_pow] at h
  rcases h with ⟨hw,hb,hf⟩ | ⟨hw,hb,hf⟩
  · exact .inl ⟨hw, fun p => by rw [hb]; rfl, hf⟩
  · exact .inr ⟨hw, fun p => by rw [hb]; rfl, hf⟩

omit [FiniteDimensional ℝ E] in
lemma raw_eq {φ : Spinor → ℂ} {b : Spinor → Spinor →L[ℝ] ℝ} {g : SpinGaugeGroup}
    {h : ℝ} {v w : Spinor} {n : E →L[ℝ] Spinor} {U : Alternating E Spinor 1} {e : E →L[ℝ] E4}
    (hφ : NaturalPhi φ) (hb : NaturalReal b)
    (ha : a.Regular θ) (hg : a.Adapted θ (SpinGaugeGroup.rot g))
    (he : e = TwistedAlmostKahler.inFrame θ (SpinGaugeGroup.rot g))
    (hv : w = SpinGaugeGroup.pos g⁻¹ v)
    (hu : ∀ p, U.to1 p = SpinGaugeGroup.pos g⁻¹ (n p)) :
    raw φ b a h θ v n =
      (curr₁ φ (TwistedAlmostKahler.omega e) (h • TwistedAlmostKahler.beta e) w U, curr₂ b (TwistedAlmostKahler.omega e) w U) := by
  subst w e
  have hc := compatible_smul (compatible_chosen ha hg) h
  have hm (p : Spinor) : SpinGaugeGroup.pos (chosen a θ)⁻¹ p =
      SpinGaugeGroup.pos ((chosen a θ)⁻¹ * g) (SpinGaugeGroup.pos g⁻¹ p) := by
    change _ = (SpinGaugeGroup.pos ((chosen a θ)⁻¹ * g) * SpinGaugeGroup.pos g⁻¹) p
    rw [← map_mul, mul_inv_cancel_right]
  let U' := Alternating.of1 ((SpinGaugeGroup.pos (chosen a θ)⁻¹).toContinuousLinearMap ∘L n)
  have hu' p : U'.to1 p = SpinGaugeGroup.pos ((chosen a θ)⁻¹ * g) (U.to1 p) := by
    rw [hu]; exact hm _
  exact Prod.ext (hc.curr₁_eq hφ (hm v) hu') (hc.curr₂_eq hb (hm v) hu')

end Yamabe.Monopole.Defect.PointwiseIdentity

end
end OAI

namespace OAI

/-!
Construct the global currents by making an arbitrary pointwise choice
of adapted frame. Their germs agree with the currents computed in a smooth
adapted frame, so the pointwise estimates transfer to the global currents.

At a point where twisted almost-Kähler data are valid choose a *smooth* combined frame g
realizing the presentation. Equivalently transport equation and configuration
to trivial bundles. `CalibrationHypotheses` keeps track of the input data and choice.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity
open Manifolds
open scoped NormedInstances
open Complex (I)

open Filter Topology Set

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {q : Equation X} {z : Configuration X} {B : Bundle X SpinGaugeGroup} {g : X → SpinGaugeGroup}
variable [FiniteDimensional ℝ E] [RegularModel X ⊤]
variable {x : X} {a : X → TwistedAlmostKahler E} {α : Form X ℝ 1} {k : Calibration.Coefficients} {H t : ℝ}

def pairCurrent (k : Calibration.Coefficients) (H : ℝ) (a : X → TwistedAlmostKahler E)
    (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X) (x : X) :=
  raw k.potentialCorrection k.auxiliaryForm (a x) (H * (a x).q) (q.solderForm x) (z.v x) (q.nabla B z.A z.v x)

structure CalibrationHypotheses (k : Calibration.Coefficients) (t H : ℝ)
    (a : X → TwistedAlmostKahler E)
    (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (x : X) (g : X → SpinGaugeGroup) (α : Form X ℝ 1) : Prop where
  k_good : k.CalibrationConditions
  bundle : B.Regular ⊤
  equation : q.RegularBackground B.rotationBundle
  config : B.SmoothConfig ⊤ z
  conn : q.rotationConnection =ᶠ[𝓝 x] TwistedAlmostKahler.conn B.rotationBundle q.solderForm a
  prescription : q.prescription x = TwistedAlmostKahler.prescription k t H (a x) (q.solderForm x)
  g_a : B.SmoothFrameAt ⊤ g x
  pres : TwistedAlmostKahler.Presents q.solderForm.orient q.metric a (fq B g q).solderForm α x

namespace CalibrationHypotheses

variable (h : CalibrationHypotheses k t H a q B z x g α)
include h

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
lemma inv_all (y : X) : (q.solderForm y).IsInvertible :=
  (h.equation.solder y (mem_univ _)).2.self_of_nhdsWithin (mem_insert ..)

omit [FiniteDimensional ℝ E] in
lemma adapted : ∀ᶠ y in 𝓝 x, (a y).Regular (q.solderForm y) ∧
    (a y).Adapted (q.solderForm y) (SpinGaugeGroup.rot (g y)) := by
  filter_upwards [h.pres.eventually] with y hy
  refine ⟨TwistedAlmostKahler.Valid.regular ⟨_,_,hy⟩ (h.inv_all y), hy.adapted ?_⟩
  rw [fq_theta]

lemma half : Half (fq B g q) α x where
  pot := fq_pot h.bundle h.equation h.g_a h.pres h.conn.eq_of_nhds
  curv p p' := by
    have hB := h.bundle x
    have he := h.pres.curv_conn (hB.push SpinGaugeGroup.rot) (h.equation.solder x (mem_univ _))
      (h.g_a.push SpinGaugeGroup.rot) (by rw [fq_theta]; exact Eventually.of_forall fun _ => rfl)
      ![p,p']
    let C : Bundle X SpinGaugeGroup := 1
    have hC : C.RegularAt 2 x := Bundle.regular_one x
    let u := SpinGaugeGroup.rot ∘ g⁻¹
    change (C.rotationBundle.curvatureWithin (B.rotationBundle.gaugeWithin C.rotationBundle u q.rotationConnection univ) univ x ![p,p']).1 = _
    rw [Bundle.curvatureWithin_gaugeWithin (P := B.rotationBundle) (Q := C.rotationBundle) (u := u) (mem_univ x) uniqueDiffOnLeaves_univ
        ((hB.of_le le_top).push SpinGaugeGroup.rot) (hC.push SpinGaugeGroup.rot)
        ((h.equation.alpha x (mem_univ _)).of_le le_top) ((h.g_a.smoothBundleMapAt.inv.of_le le_top).push SpinGaugeGroup.rot),
      Bundle.curvatureWithin_congr (mem_univ x) (h.conn.filter_mono nhdsWithin_le_nhds),
      show u x = (SpinGaugeGroup.rot (g x))⁻¹ from map_inv _ _,
      halfSpin, ← neg_div]
    exact he

lemma good : (flat H a (fq B g q) (fz B g z) α).FrameIdentitiesAt x := by
  have hx := mem_univ x
  have hB := h.bundle x
  have hC : (1 : Bundle X SpinGaugeGroup).RegularAt ⊤ x := Bundle.regular_one x
  have hg := h.g_a.smoothBundleMapAt.inv
  refine flat_good ?_ ⟨?_,?_⟩ h.pres h.half H
  · exact (h.equation.alpha x hx).gaugeWithin hx uniqueDiffOnLeaves_univ (hB.push SpinGaugeGroup.rot)
      (hC.push SpinGaugeGroup.rot) (hg.push SpinGaugeGroup.rot)
  · exact (h.config x).1.gaugeWithin hx uniqueDiffOnLeaves_univ (hB.push SpinGaugeGroup.adj)
      (hC.push SpinGaugeGroup.adj) (hg.push SpinGaugeGroup.adj)
  · exact (hg.push SpinGaugeGroup.pos).cle_apply (h.config x).2

omit [FiniteDimensional ℝ E] in
lemma germ :
    let f := flat H a (fq B g q) (fz B g z) α
    pairCurrent k H a q B z =ᶠ[𝓝 x] fun y => (f.J₁ k.potentialCorrection y, f.J₂ k.auxiliaryForm y) := by
  have he : ∀ᶠ y in 𝓝 x, B.SmoothFrameAt 1 g y :=
    (h.g_a.of_le le_top).eventually ((h.bundle x).of_le le_top)
  intro f
  filter_upwards [he, h.adapted] with y hy ha
  apply raw_eq (U := f.U y) (e := f.e y) (w := f.v y)
    (phiNatural h.k_good) (thetaNatural h.k_good) ha.1 ha.2 (congrFun (fq_theta (B := B)) y) rfl
  intro p
  exact DFunLike.congr_fun (nab_cov h.bundle hy ((h.config y).v.of_le le_top)) p

omit [FiniteDimensional ℝ E] in
lemma plus :
    (flat H a (fq B g q) (fz B g z) α).F x =
      SpinGaugeGroup.selfDual (g x)⁻¹ (q.Fplus B z.A x) :=
  Equation.FplusWithin_gaugeW (r := fq B g q) (k := g⁻¹) (mem_univ x) uniqueDiffOnLeaves_univ rfl
    ((h.bundle x).of_le le_top) (Bundle.regular_one x)
    (h.g_a.smoothBundleMapAt.inv.of_le le_top) ((h.config x).1.of_le le_top)

omit [FiniteDimensional ℝ E] in
lemma cliff :
    cliffSum ((flat H a (fq B g q) (fz B g z) α).w x) =
      SpinGaugeGroup.neg (g x)⁻¹ (q.dirac B z.A z.v x) :=
  calc
    _ = (fq B g q).dirac 1 (fz B g z).A (fz B g z).v x :=
      (Dirac.contract_apply_sum E4.basis Spinor.cliff ((fq B g q).solderForm x)
        ((fq B g q).nabla 1 (fz B g z).A (fz B g z).v x)).symm
    _ = _ := Equation.diracWithin_gaugeW (k := g⁻¹) (mem_univ x) uniqueDiffOnLeaves_univ rfl rfl
      ((h.bundle x).of_le le_top) (Bundle.regular_one x)
      (h.g_a.smoothBundleMapAt.inv.of_le le_top) ((h.config x).2.of_le le_top)

omit [FiniteDimensional ℝ E] in
lemma prescription_eq :
    let f := flat H a (fq B g q) (fz B g z) α
    k.prescription t (f.h x) (f.v x) = SpinGaugeGroup.selfDual (g x)⁻¹ (q.prescription x (z.v x)) := by
  rw [h.prescription]
  obtain ⟨ha, hg⟩ := h.adapted.self_of_nhds
  exact (ha.prescription_eq h.k_good hg t H (z.v x)).symm

lemma cert :
    Certificate k t H a q B z (fun y => (pairCurrent k H a q B z y).1)
      (fun y => (pairCurrent k H a q B z y).2) x
      (flat H a (fq B g q) (fz B g z) α) where
  good := h.good
  weight := rfl
  norm := (SpinGaugeGroup.norm_pos _ _).symm
  kineticDensity := by
    change _ = (fq B g q).kineticDensity 1 (fz B g z) x
    exact (Equation.kinW_actW uniqueDiffOnLeaves_univ (mem_univ _) (fun _ _ => h.bundle _)
      (fun _ _ => Bundle.regular_one _) h.equation
      (fun y _ => ⟨(h.config y).1.of_le le_top, (h.config y).2.of_le le_top⟩)
      (h.g_a.smoothBundleMapAt.inv.of_le le_top)).symm
  residual_eq := by
    rw [residual, h.plus, h.cliff, h.prescription_eq, ← map_sub, Prod.norm_def, Prod.norm_def]
    simp only [SpinGaugeGroup.norm_selfDual, SpinGaugeGroup.norm_neg]
    rfl
  normB := by rw [h.plus, DualityComponents.partB, SpinGaugeGroup.norm_node_selfDual]
  normH := by
    rw [h.plus, DualityComponents.parts.right_eq, DualityComponents.parts.right_eq, DualityComponents.partB, SpinGaugeGroup.node_selfDual, ← map_sub,
      SpinGaugeGroup.norm_selfDual]
  wedgeCoefficients := by rw [h.pres.represents.torsion_eq]; rfl
  short := by rw [h.pres.represents.torsion_eq]; rfl
  reg :=
    let ha := h.adapted.self_of_nhds
    ha.1.distRegularOrbit_eq ha.2 _
  all :=
    let ha := h.adapted.self_of_nhds
    ha.1.distCalibratedOrbits_eq ha.2 _
  topScalar p := congrFun (q.solderForm.topScalar_rotate (SpinGaugeGroup.rot ∘ g⁻¹) p).symm x
  altNorm p := congrFun (q.solderForm.altNorm_rotate (SpinGaugeGroup.rot ∘ g⁻¹) p).symm x
  germ₁ := h.germ.fun_comp Prod.fst
  germ₂ := h.germ.fun_comp Prod.snd

end CalibrationHypotheses

public lemma certificate_exists
    (hk : k.CalibrationConditions)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) (hz : B.SmoothConfig ⊤ z) :
    ∃ J₁ J₂, ∀ x,
      TwistedAlmostKahler.Valid q.solderForm.orient q.metric a x →
      q.rotationConnection =ᶠ[𝓝 x] TwistedAlmostKahler.conn B.rotationBundle q.solderForm a →
      q.prescription x = TwistedAlmostKahler.prescription k t H (a x) (q.solderForm x) →
      ∃ f, Certificate k t H a q B z J₁ J₂ x f := by
  refine ⟨(fun y => (pairCurrent k H a q B z y).1),
    (fun y => (pairCurrent k H a q B z y).2), ?_⟩
  intro x valid conn rx
  obtain ⟨g, α, hg, hp⟩ : ∃ g α, B.SmoothFrameAt ⊤ g x ∧
      TwistedAlmostKahler.Presents q.solderForm.orient q.metric a (fq B g q).solderForm α x := by
    obtain ⟨e,α,hp⟩ := valid
    obtain ⟨g,hg,he⟩ := hp.comb_frame (hB x) (hq.solder x (mem_univ _))
    refine ⟨g, α, hg, ?_⟩
    rw [fq_theta]
    exact hp.congr' .rfl .rfl .rfl he .rfl
  exact ⟨_, (CalibrationHypotheses.mk hk hB hq hz conn rx hg hp).cert⟩

end Yamabe.Monopole.Defect.PointwiseIdentity

end

end OAI
