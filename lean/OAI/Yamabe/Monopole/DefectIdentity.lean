module

public import OAI.Yamabe.Monopole.DefectFrame
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Manifolds.Alternating.LowDegree
import OAI.Yamabe.Manifolds.Form.Linearity
import OAI.Yamabe.Manifolds.FormWedge
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
Exterior derivative calculation of the two currents.

For any equivariant 1-form B on matter space (real or complex), put
Y = B(v)U with U the covariant derivative. Its twisted derivative is

  ∇Y = dB_v(U) ∧ U + B(v)(curvature⋅v).

Taking the product with ω or β gives the self-dual curvature components.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity
open Manifolds
open scoped NormedInstances
open Complex (I)

namespace Frame

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : Frame X} {x : X}
variable {θ : Spinor → Spinor →L[ℝ] ℝ}
variable {C : Spinor → Spinor →L[ℝ] ℂ}
variable {φ : Spinor → ℂ}

section
variable (f)

def Y (B : Spinor → Spinor →L[ℝ] V) : Form X V 1 :=
  fun x => Alternating.map (B (f.v x)) (f.U x)

def Jr (B : Spinor → Spinor →L[ℝ] ℝ) : Form X ℝ 3 :=
  fun x => rpiece B (f.W x) (f.v x) (f.U x)

def Jc (B : Spinor → Spinor →L[ℝ] ℂ) : Form X ℂ 3 :=
  fun x => spinorWedgeTerm B (f.H x) (f.v x) (f.U x)

def rhsY (B : Spinor → Spinor →L[ℝ] V) (x : X) (p q : E) : V :=
  rhs B (f.v x) (f.u x p) (f.u x q) (f.R x p q (f.v x))

end

private lemma F_expand (f : Frame X) (x : X) :
    let e := f.e.frame x
    f.F x = DualityComponents.mk
      (f.G x ![e 0, e 1] + f.G x ![e 2, e 3])
      (f.G x ![e 0, e 2] - f.G x ![e 1, e 3])
      (f.G x ![e 0, e 3] + f.G x ![e 1, e 2]) := by
  dsimp only
  have hh (i j : Fin 4) :
      (fun k => (f.e x).inverse (![E4.basis i, E4.basis j] k)) =
      ![f.e.frame x i, f.e.frame x j] := by
    funext k; fin_cases k <;> rfl
  rw [F, Solder.sd, DualityComponents.plusVia_apply, DualityComponents.plus_apply]
  simp only [Alternating.pull_apply, hh]

private lemma e_frame (h : f.FrameIdentitiesAt x) (i : Fin 4) :
    f.e x (f.e.frame x i) = E4.basis i :=
  h.inv.self_apply_inverse _

private lemma W_entries (h : f.FrameIdentitiesAt x) :
    let w (i j : Fin 4) := f.W x ![f.e.frame x i, f.e.frame x j]
    w 0 1 = 1 ∧ w 2 3 = 1 ∧ w 0 2 = 0 ∧ w 1 3 = 0 ∧ w 0 3 = 0 ∧ w 1 2 = 0 := by
  simp [W, TwistedAlmostKahler.omega_apply, e_frame h]

private lemma w_delta (h : f.FrameIdentitiesAt x) {Z : Alternating E ℝ 2}
    (hz : ∀ p q, Z ![p,q] = f.rhsY θ x p q) :
    Alternating.scalarWedge (f.W x) Z (f.e.frame x) = delta θ (f.v x) (f.w x) (f.F x) := by
  obtain ⟨a,b,c,d,e,g⟩ := W_entries h
  let p := f.e.frame x
  calc
    _ = Z ![p 0, p 1] + Z ![p 2, p 3] := by
      simp [Alternating.scalarWedge_two_two, a, b, c, d, e, g, p, add_comm]
    _ = _ := by
      simp only [p, hz, rhsY, R, a, b]
      exact rhs_sum_delta θ _ (f.w x) _ (by rw [F_expand]; rfl)

local notation "cwedge" => Alternating.wedge (ContinuousLinearMap.mul ℝ ℂ)

private lemma w_gamma (h : f.FrameIdentitiesAt x) {Z : Alternating E ℂ 2}
    (hz : ∀ p q, Z ![p,q] = f.rhsY C x p q) :
    cwedge (TwistedAlmostKahler.beta (f.e x)) Z (f.e.frame x) =
      gamma C (f.v x) (f.w x) (f.F x) := by
  obtain ⟨_,_,c,d,e,g⟩ := W_entries h
  let p := f.e.frame x
  calc
    _ = (Z ![p 0, p 2] - Z ![p 1, p 3]) +
        I * (Z ![p 0, p 3] + Z ![p 1, p 2]) := by
      simp [Alternating.wedge_two_two, TwistedAlmostKahler.beta_apply, e_frame h, p]
      ring
    _ = _ := by
      simp only [p, hz, rhsY, R, c, d, e, g]
      exact rhs_sum_gamma C _ (f.w x) _ (by rw [F_expand]; rfl) (by rw [F_expand]; rfl)

private lemma twist_assoc (a : Alternating E ℝ 1) (b : Alternating E ℂ 2) (c : Alternating E ℂ 1) :
    cwedge (I • Alternating.scalarWedge a b) c =
      cwedge b (I • Alternating.scalarWedge a c) := by
  let m := ContinuousLinearMap.mul ℝ ℂ
  change Alternating.wedge m (Alternating.map (m I) (Alternating.scalarWedge a b)) c =
    Alternating.wedge m b (Alternating.map (m I) (Alternating.scalarWedge a c))
  rw [Alternating.wedge_map_left m (m I) (I • m) (fun x y => mul_assoc I x y),
    Alternating.wedge_map_right m (m I) (I • m) (fun x y => mul_left_comm x I y),
    Alternating.wedge_scalarWedge_left, Alternating.wedge_scalarWedge_right]
  norm_num

private lemma twist_eval (a : Alternating E ℝ 1) (c : Alternating E ℂ 1)
    (Z : Alternating E ℂ 2) (p q : E) :
    (Z - I • Alternating.scalarWedge a c) ![p,q] =
      Z ![p,q] +
        (-I * a.to1 p * c.to1 q - -I * a.to1 q * c.to1 p) := by
  simp [Alternating.scalarWedge_one_one]
  ring

variable [FiniteDimensional ℝ E] [RegularModel X ⊤]
open scoped ContDiff

namespace FrameIdentitiesAt

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private lemma sy {B : Spinor → Spinor →L[ℝ] V} (h : f.FrameIdentitiesAt x) (hB : ContDiff ℝ ∞ B) :
    FormAt (f.Y B) x := by
  exact Bundle.SmoothSectionWithin.alternatingTensors_map_one h.su ((SmoothAt.of_contDiff hB).comp h.sv)

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private lemma sr (h : f.FrameIdentitiesAt x) (hθ : NaturalReal θ) : FormAt (f.Jr θ) x := by
  have hv := Bundle.SmoothSectionWithin.alternatingTensors_scalarWedge h.sw (h.sy hθ.smooth)
  exact hv

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private lemma sc (h : f.FrameIdentitiesAt x) (hC : NaturalComplex C) : FormAt (f.Jc C) x := by
  have hv := Bundle.SmoothSectionWithin.alternatingTensors_wedge_one h.sh (h.sy hC.smooth) (smoothWithin_const (y := ContinuousLinearMap.mul ℝ ℂ))
  exact hv

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private lemma scre (h : f.FrameIdentitiesAt x) (hC : NaturalComplex C) :
    FormAt (fun y => Alternating.map Complex.reCLM (f.Jc C y)) x :=
  Bundle.SmoothSectionWithin.alternatingTensors_map_one (h.sc hC) smoothWithin_const

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
lemma smooth₁ (h : f.FrameIdentitiesAt x) (hφ : NaturalPhi φ) : FormAt (f.J₁ φ) x := by
  exact Bundle.SmoothSectionAt.const_smul (Bundle.SmoothSectionAt.add (h.sr eta_natural) (h.scre (tau_natural hφ))) 2

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
lemma smooth₂ (h : f.FrameIdentitiesAt x) (hθ : NaturalReal θ) : FormAt (f.J₂ θ) x := by
  exact Bundle.SmoothSectionAt.const_smul (h.sr hθ) 2

omit [FiniteDimensional ℝ E] in
private lemma dy {B : Spinor → Spinor →L[ℝ] V} (h : f.FrameIdentitiesAt x) (hB : ContDiff ℝ ∞ B)
    (L : E → V → V) (he : ∀ p, InfinitesimallyEquivariant B (f.D x p) (L p)) (p q : E) :
    exteriorDerivative (f.Y B) x ![p,q] + (L p ((f.Y B x).to1 q) - L q ((f.Y B x).to1 p)) =
      f.rhsY B x p q := by
  have aux : exteriorDerivative (f.Y B) x ![p,q] =
      (fderiv ℝ B (f.v x) (diff f.v x p) (f.u x q) -
       fderiv ℝ B (f.v x) (diff f.v x q) (f.u x p)) +
      B (f.v x) (exteriorDerivative f.U x ![p,q]) := by
    have sv : SmoothAt 1 f.v x := h.sv.of_le le_top
    have sb : SmoothAt 1 B (f.v x) := (SmoothAt.of_contDiff hB).of_le le_top
    change exteriorDerivative (fun y => Alternating.map ((B ∘ f.v) y) (f.U y)) x ![p,q] = _
    rw [exteriorDerivative_map (sb.comp sv) (Bundle.SmoothSectionAt.of_le h.su le_top), diff_comp sb sv, diff_selfModel,
      Alternating.castDegree_rfl, ContinuousAlternatingMap.add_apply, Alternating.wedge_one_one, add_comm]
    rfl
  rw [aux]
  exact current_eq (he p) (he q) _ _ _ _ (h.nab p) (h.nab q) (h.curv p q)

variable [InfinitesimalGaugePaths]

omit [FiniteDimensional ℝ E] in
private lemma dr_jr (h : f.FrameIdentitiesAt x) (hθ : NaturalReal θ) :
    exteriorDerivative (f.Jr θ) x (f.e.frame x) =
      delta θ (f.v x) (f.w x) (f.F x) := by
  have dz : exteriorDerivative (f.Jr θ) x = Alternating.scalarWedge (f.W x) (exteriorDerivative (f.Y θ) x) := by
    refine (exteriorDerivative_scalarWedge (Bundle.SmoothSectionAt.of_le h.sw le_top) (Bundle.SmoothSectionAt.of_le (h.sy hθ.smooth) le_top)).trans ?_
    rw [Alternating.castDegree_rfl, h.dw]
    simp
  rw [dz]
  apply w_delta h
  intro p q
  simpa only [sub_self, add_zero] using
    h.dy hθ.smooth (fun _ _ => 0) (fun _ => hθ.infEq _ _) p q

omit [FiniteDimensional ℝ E] in
private lemma dr_jc (h : f.FrameIdentitiesAt x) (hC : NaturalComplex C) :
    exteriorDerivative (f.Jc C) x (f.e.frame x) =
      f.h x • (torsionTerm C (f.wedgeCoefficients x) (f.v x) (f.w x) +
        gamma C (f.v x) (f.w x) (f.F x)) := by
  let Z := exteriorDerivative (f.Y C) x - I • Alternating.scalarWedge (f.α x) (f.Y C x)
  have hz (p q : E) : Z ![p,q] = f.rhsY C x p q := by
    unfold Z
    rw [twist_eval]
    exact h.dy hC.smooth (fun p r => -I * (f.α x).to1 p * r)
      (fun _ => hC.infEq _ _) p q
  have dz : exteriorDerivative (f.Jc C) x = f.h x •
      (cwedge (f.N x) (f.Y C x) + cwedge (TwistedAlmostKahler.beta (f.e x)) Z) := by
    have aux : exteriorDerivative (f.Jc C) x = cwedge (exteriorDerivative f.H x) (f.Y C x) +
      cwedge (f.H x) (exteriorDerivative (f.Y C) x) := by
      refine (exteriorDerivative_wedge (Bundle.SmoothSectionAt.of_le h.sh le_top) (Bundle.SmoothSectionAt.of_le (h.sy hC.smooth) le_top)
        (ContinuousLinearMap.mul ℝ ℂ)).trans ?_
      rw [Alternating.castDegree_rfl]
      norm_num
    rw [aux, smul_add, ← Alternating.wedge_smul_left, ← Alternating.wedge_smul_left,
      ← h.dh, Alternating.wedge_add_left, twist_assoc]
    rw [show f.h x • TwistedAlmostKahler.beta (f.e x) = f.H x from rfl]
    unfold Z
    rw [Alternating.wedge_sub_right]
    abel
  rw [dz, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    w_gamma h hz]
  rw [show f.e.frame x = TwistedAlmostKahler.frame (f.e x) from rfl, TwistedAlmostKahler.wedge_wedgeCoefficients _ _ _ h.inv]
  rfl

omit [FiniteDimensional ℝ E] in
lemma derivative₁ (h : f.FrameIdentitiesAt x) (hφ : NaturalPhi φ) :
    f.e.topScalar (exteriorDerivative (f.J₁ φ)) x =
      dj₁ φ (f.h x) (f.wedgeCoefficients x) (f.v x) (f.w x) (f.F x) := by
  have dz : exteriorDerivative (f.J₁ φ) x = (2:ℝ) • (exteriorDerivative (f.Jr eta) x +
      Alternating.map Complex.reCLM (exteriorDerivative (f.Jc (tau φ)) x)) := by
    change exteriorDerivative (fun y => (2:ℝ) • (f.Jr eta y + Alternating.map Complex.reCLM (f.Jc (tau φ) y))) x = _
    rw [exteriorDerivative_const_smul, exteriorDerivative_add (Bundle.SmoothSectionAt.of_le (h.sr eta_natural) le_top)
      (Bundle.SmoothSectionAt.of_le (h.scre (tau_natural hφ)) le_top),
      exteriorDerivative_map_const (Bundle.SmoothSectionAt.of_le (h.sc (tau_natural hφ)) le_top)]
  rw [Solder.topScalar, dz, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, Alternating.map_apply,
    h.dr_jr eta_natural, h.dr_jc (tau_natural hφ), map_smul]
  rfl

omit [FiniteDimensional ℝ E] in
lemma derivative₂ (h : f.FrameIdentitiesAt x) (hθ : NaturalReal θ) :
    f.e.topScalar (exteriorDerivative (f.J₂ θ)) x =
      dj₂ θ (f.v x) (f.w x) (f.F x) := by
  have dz : exteriorDerivative (f.J₂ θ) x = (2:ℝ) • exteriorDerivative (f.Jr θ) x := exteriorDerivative_const_smul 2 (f.Jr θ)
  rw [Solder.topScalar, dz, ContinuousAlternatingMap.smul_apply, h.dr_jr hθ]
  rfl

end FrameIdentitiesAt
end Frame
end Yamabe.Monopole.Defect.PointwiseIdentity

end

end OAI
