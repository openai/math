module

public import OAI.Yamabe.Localization.SignProfiles
public import OAI.Yamabe.Localization.SignDef
import OAI.Yamabe.Localization.SignBranches
import OAI.Yamabe.Manifolds.ProductModel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace OAI

/-!
# Tests constructed from matter profiles

Analytic part of the orbit argument, independent of representation and calibration
details. We prescribe one pointwise lift and matter representative (no regularity)
to define the signals, then evaluate and differentiate in local smooth frames.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Localization.Sign

open Manifolds Set Filter
open scoped Topology Yamabe.NormedInstances ContDiff

venues X E
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## Differentiation in a frame -/

@[expose] public def DerivativeBound (g : Riemannian X) (x : X) (e : ℝ) (f : X → ℝ) : Prop :=
  SmoothAt 1 f x ∧ ∀ v, diff f x v ^ 2 ≤ g x v v * e

namespace DerivativeBound

variable {g : Riemannian X} {x : X} {e : ℝ} {f f' : X → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma congr (h : DerivativeBound g x e f) (hf : f' =ᶠ[𝓝 x] f) : DerivativeBound g x e f' :=
  ⟨h.1.congr_of_eventuallyEq hf, by rw [diff_congr hf]; exact h.2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma zero (hg : ∀ v, 0 ≤ g x v v) (he : 0 ≤ e) : DerivativeBound g x e (fun _ => 0) :=
  ⟨smoothAt_const, fun v => by simpa [diff_const] using mul_nonneg (hg v) he⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma neg (h : DerivativeBound g x e f) : DerivativeBound g x e (fun y => -f y) := by
  have hs : SmoothAt 1 (-id) (f x) := SmoothAt.of_contDiff contDiff_id.neg
  change DerivativeBound g x e ((-id) ∘ f)
  refine ⟨hs.comp h.1, fun v => ?_⟩
  rw [diff_comp hs h.1, diff_selfModel, fderiv_neg, fderiv_id]
  change (-diff f x v) ^ 2 ≤ _
  rw [neg_sq]
  exact h.2 v

lemma ψ_deriv (x : ℝ) : HasDerivAt ψ (6 * τ x) x := by
  convert ((hasDerivAt_id' x).pow 2).mul
    (((hasDerivAt_id' x).const_mul 2).const_sub 3) using 1 <;> try rfl
  simp only [τ, Pi.pow_apply]
  ring

lemma speed_formula {b : V → ℝ} (hb : Differentiable ℝ b) (t : ℝ) (z : V) (u : ℝ) (w : V) :
    fderiv ℝ (fun y : ℝ × V => ψ y.1 * b y.2) (t,z) (u,w) =
      6 * τ t * u * b z + ψ t * fderiv ℝ b z w := by
  have h1 := (ψ_deriv t).hasFDerivAt.comp (f := Prod.fst) (t,z) hasFDerivAt_fst
  have h2 := (hb z).hasFDerivAt.comp (f := Prod.snd) (t,z) hasFDerivAt_snd
  change fderiv ℝ ((ψ ∘ Prod.fst) * (b ∘ Prod.snd)) (t,z) (u,w) = _
  rw [(h1.mul h2).fderiv]
  simp
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma of_speed {b : V → ℝ} (hb : ContDiff ℝ ∞ b)
    {χ : X → ℝ} (hχ : SmoothAt 1 χ x) {m : X → V} (hm : SmoothAt 1 m x)
    {k C : ℝ} (hs : SpeedBound b (m x) (χ x) k C e)
    (hg : ∀ v, 0 ≤ g x v v)
    (hdχ : ∀ v, diff χ x v ^ 2 ≤ C * g x v v)
    (hc : ∀ v, ∃ w, ‖w‖ ^ 2 ≤ k * g x v v ∧
      fderiv ℝ b (m x) (diff m x v) = fderiv ℝ b (m x) w) :
    DerivativeBound g x e (fun y => ψ (χ y) * b (m y)) := by
  have hψ : ContDiff ℝ ∞ ψ :=
    (contDiff_id.pow 2).mul (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hs' : SmoothAt 1 (fun y : ℝ × V => ψ y.1 * b y.2) (χ x, m x) :=
    (SmoothAt.of_contDiff (n := ⊤)
      ((hψ.comp contDiff_fst).mul (hb.comp contDiff_snd))).of_le le_top
  refine ⟨hs'.comp (f := fun y => (χ y, m y)) (hχ.prodMk hm), fun v => ?_⟩
  obtain ⟨w, hw, he⟩ := hc v
  change diff ((fun y : ℝ × V => ψ y.1 * b y.2) ∘ (fun y => (χ y,m y))) x v ^ 2 ≤ _
  rw [diff_comp (f := fun y => (χ y, m y)) hs' (hχ.prodMk hm), diff_prodMk hχ hm, diff_selfModel,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    speed_formula (hb.differentiable (by simp)), he]
  exact hs _ _ w (hg v) (hdχ v) hw

end DerivativeBound

/-! ## Abstract setting -/

section
variable (X V)

/-- Fields and the chosen pointwise representatives. -/
public structure TestFields where
  g : Riemannian X
  U : Set X
  axis : X → Set (Alternating E ℝ 2)
  lift : Form X ℝ 2
  rep : X → V
  p : Profiles V
  chi : X → ℝ
  reg : X → ℝ
  dist : X → ℝ
  kineticDensity : X → ℝ

end

namespace TestFields

variable (S : TestFields X V)

@[expose] public section

def regularOrbitError (x : X) := S.chi x * S.reg x ^ 2
def distanceError (x : X) := S.chi x * S.dist x ^ 2
def labelError (x : X) := errL (S.chi x) (S.dist x) (S.kineticDensity x)
def cutoffError (x : X) := errA (S.chi x) (S.reg x) (S.kineticDensity x)

def labelSq (x : X) := (ψ (S.chi x) * S.p.label (S.rep x)) ^ 2

open Classical in
def signal (x : X) (z : Alternating E ℝ 2) :=
  let a := ψ (S.chi x) * S.p.label (S.rep x)
  if z = S.lift x then a else -a

def orbitCutoff (x : X) := ψ (S.chi x) * S.p.orbitCutoff (S.rep x)

def Bounds (C ρ L : ℝ) (x : X) (z : V) :=
  Estimates S.p z (S.chi x) (S.reg x) (S.dist x) (S.kineticDensity x) C ρ L

/-- Pointwise compatibility of the two representatives at an overlap. -/
structure CompatibleFrames (x : X) (om : Alternating E ℝ 2) (m : V) : Prop where
  axis : S.axis x = {om, -om}
  ne_neg : om ≠ -om
  orbitCutoff : S.p.orbitCutoff (S.rep x) = S.p.orbitCutoff m
  parity :
    (S.lift x = om ∧ S.p.label (S.rep x) = S.p.label m) ∨
    (S.lift x = -om ∧ S.p.label (S.rep x) = -S.p.label m)

/-- Representatives in a smooth local frame, with control by kinetic energy.
The correction replacing the ordinary derivative by a covariant derivative
should not affect derivatives of the profiles. -/
structure Frame (C ρ L : ℝ) (x : X) (om : Form X ℝ 2) (m : X → V) : Prop where
  lift : ((1 : VectorBundle X ℝ).forms 2).SmoothSectionAt ⊤ om x
  field : SmoothAt 1 m x
  compat : ∀ᶠ y in 𝓝 x, S.CompatibleFrames y (om y) (m y)
  bounds : S.Bounds C ρ L x (m x)
  corrected (v) : ∃ w, ‖w‖ ^ 2 ≤ S.kineticDensity x * S.g x v v ∧
    fderiv ℝ S.p.label (m x) (diff m x v) = fderiv ℝ S.p.label (m x) w ∧
    fderiv ℝ S.p.orbitCutoff (m x) (diff m x v) = fderiv ℝ S.p.orbitCutoff (m x) w

structure CutoffBounds (C ρ L : ℝ) : Prop where
  one_le : 1 ≤ L
  label_smooth : ContDiff ℝ ∞ S.p.label
  orbitCutoff_smooth : ContDiff ℝ ∞ S.p.orbitCutoff
  metric (x v) : 0 ≤ S.g x v v
  chi : Smooth 1 S.chi
  chi_mem (x) : S.chi x ∈ Icc (0:ℝ) 1
  chi_support : tsupport S.chi ⊆ S.U
  slope (x v) : diff S.chi x v ^ 2 ≤ C * S.g x v v
  kineticDensity : Continuous S.kineticDensity
  kineticDensity_nonneg (x) : 0 ≤ S.kineticDensity x
  guard : Continuous S.regularOrbitError
  loss : Continuous S.distanceError
  bounds (x) : S.Bounds C ρ L x (S.rep x)
  frame (x) : x ∈ tsupport S.chi → ∃ om m, S.Frame C ρ L x om m

end

/-! ## Verification -/

variable {S} {x : X} {C ρ L : ℝ}

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [NormedAddCommGroup V] [NormedSpace
    ℝ V]

lemma signalSq (z : Alternating E ℝ 2) : S.signal x z ^ 2 = S.labelSq x := by
  simp only [signal, labelSq]
  split
  · rfl
  · exact neg_sq _

lemma CompatibleFrames.signal {om m} (h : S.CompatibleFrames x om m) :
    S.signal x om = ψ (S.chi x) * S.p.label m ∧
    S.signal x (-om) = -(ψ (S.chi x) * S.p.label m) := by
  rcases h.parity with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [TestFields.signal, h1, h2, h.ne_neg.symm]
  · simp [TestFields.signal, h1, h2, h.ne_neg]

lemma signal_zero (hx : S.chi x = 0) (z : Alternating E ℝ 2) : S.signal x z = 0 := by
  simp [signal, hx, ψ]

end

namespace CutoffBounds

variable (h : S.CutoffBounds C ρ L)
include h

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

lemma L_nonneg : 0 ≤ L := zero_le_one.trans h.one_le

public lemma continuous_T : Continuous S.labelError :=
  (h.loss.add (h.chi.continuous.mul h.kineticDensity)).add
    (h.chi.continuous.mul (continuous_const.sub h.chi.continuous))

public lemma continuous_F : Continuous S.cutoffError :=
  h.guard.add (h.chi.continuous.mul h.kineticDensity)

public lemma T_nonneg (x : X) : 0 ≤ S.labelError x :=
  errL_nonneg (h.chi_mem x) (h.kineticDensity_nonneg x)

public lemma F_nonneg (x : X) : 0 ≤ S.cutoffError x :=
  errA_nonneg (h.chi_mem x) (h.kineticDensity_nonneg x)

lemma neg (x : X) (z) (hz : z ∈ S.axis x) : S.signal x (-z) = -S.signal x z := by
  by_cases hx : x ∈ tsupport S.chi
  · obtain ⟨om, m, hf⟩ := h.frame x hx
    have hc := hf.compat.self_of_nhds
    rw [hc.axis] at hz
    rcases hz with rfl | hz
    · rw [hc.signal.1, hc.signal.2]
    · rw [mem_singleton_iff.mp hz, neg_neg, hc.signal.1, hc.signal.2, neg_neg]
  · have he := image_eq_zero_of_notMem_tsupport hx
    rw [signal_zero he, signal_zero he, neg_zero]

end

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma slowLabel {w} (hw : ((1 : VectorBundle X ℝ).forms 2).SmoothSectionAt ⊤ w x)
    (ha : ∀ᶠ y in 𝓝 x, w y ∈ S.axis y) :
    DerivativeBound S.g x (L * S.labelError x) (fun y => S.signal y (w y)) := by
  by_cases hx : x ∈ tsupport S.chi
  · obtain ⟨om, m, hf⟩ := h.frame x hx
    have hs : DerivativeBound S.g x (L * S.labelError x) (fun y => ψ (S.chi y) * S.p.label (m y)) := by
      apply DerivativeBound.of_speed h.label_smooth (h.chi x) hf.field hf.bounds.label_speed
        (h.metric x) (h.slope x)
      intro v
      obtain ⟨u, h1, h2, _⟩ := hf.corrected v
      exact ⟨u, h1, h2⟩
    have hm : ∀ᶠ y in 𝓝 x, w y = om y ∨ w y = -om y := by
      filter_upwards [ha, hf.compat] with y hy hc using
        (show w y ∈ {om y, -om y} from hc.axis ▸ hy)
    rcases branches le_rfl hw hf.lift hf.compat.self_of_nhds.ne_neg hm with he | he
    · apply hs.congr
      filter_upwards [he, hf.compat] with y hy hc
      rw [hy, hc.signal.1]
    · apply hs.neg.congr
      filter_upwards [he, hf.compat] with y hy hc
      rw [hy, hc.signal.2]
  · refine (DerivativeBound.zero (h.metric x) (mul_nonneg h.L_nonneg (h.T_nonneg x))).congr ?_
    exact (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy => signal_zero hy _

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma continuous_labelSq : Continuous S.labelSq := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport S.chi
  · obtain ⟨om, m, hf⟩ := h.frame x hx
    have hm : ∀ᶠ y in 𝓝 x, om y ∈ S.axis y :=
      hf.compat.mono fun y hc => hc.axis.symm ▸ mem_insert _ _
    have he : S.labelSq = fun y => S.signal y (om y) ^ 2 :=
      funext fun _ => (signalSq _).symm
    rw [he]
    exact (h.slowLabel hf.lift hm).1.continuousAt.pow 2
  · apply continuousAt_const (y := (0:ℝ)) |>.congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    have : S.chi y = 0 := hy
    simp [labelSq, this, ψ]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma supp {f : X → ℝ} (hf : ∀ x, S.chi x = 0 → f x = 0) :
    tsupport f ⊆ S.U :=
  (closure_mono (show Function.support f ⊆ Function.support S.chi from
      fun x hx he => hx (hf x he))).trans h.chi_support

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
public theorem signTest :
    SignTest S.g S.U S.axis S.signal S.labelSq (fun x => L * S.labelError x) where
  continuous_s := h.continuous_labelSq
  tsupport_s := h.supp fun x hx => by simp [labelSq, hx, ψ]
  continuous_e := continuous_const.mul h.continuous_T
  tsupport_e := h.supp fun x hx => by simp [labelError, hx, errL, τ]
  e_nonneg x := mul_nonneg h.L_nonneg (h.T_nonneg x)
  sq _ _ _ _ := signalSq _
  neg x _ := h.neg x
  near x := (h.bounds x).label_near
  eval _ _ _ := h.slowLabel

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
public lemma orbitCutoffDerivative (x : X) : DerivativeBound S.g x
    (L * S.cutoffError x) S.orbitCutoff := by
  by_cases hx : x ∈ tsupport S.chi
  · obtain ⟨om, m, hf⟩ := h.frame x hx
    have hs : DerivativeBound S.g x (L * S.cutoffError x) (fun y => ψ (S.chi y) * S.p.orbitCutoff (m y)) := by
      apply DerivativeBound.of_speed h.orbitCutoff_smooth (h.chi x) hf.field hf.bounds.orbitCutoff_speed
        (h.metric x) (h.slope x)
      intro v
      obtain ⟨u, h1, _, h2⟩ := hf.corrected v
      exact ⟨u, h1, h2⟩
    apply hs.congr
    filter_upwards [hf.compat] with y hc
    rw [orbitCutoff, hc.orbitCutoff]
  · refine (DerivativeBound.zero (h.metric x) (mul_nonneg h.L_nonneg (h.F_nonneg x))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    have : S.chi y = 0 := hy
    simp [orbitCutoff, this, ψ]

end CutoffBounds

end TestFields
end Yamabe.Localization.Sign

end

end OAI
