module

public import OAI.Yamabe.Monopole.InfinitesimalCurrents
public import OAI.Yamabe.Monopole.GaugeMoment
public import OAI.Yamabe.Monopole.SpinorTensor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OAI

/-!
The pointwise (algebraic) part of two exterior derivative identities:

* `delta` expands d(ω ∧ Im⟨v,∇v⟩) (and d of the second current).
* `gamma` expands β ∧ ∇τ where τ uses the complex symplectic pairing.

Both with gauge curvature splitting in the self-dual components.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Monopole.Defect.PointwiseIdentity

open scoped RealInnerProductSpace ComplexConjugate
open Spinor
open Complex (I)

def energy (w : Fin 4 → Spinor) : ℝ := ∑ i, ‖w i‖ ^ 2

lemma energy_nn (w : Fin 4 → Spinor) : 0 ≤ energy w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def qs (w : Fin 4 → Spinor) : ℝ :=
  ‖w 0 + I • w 1‖ ^ 2 + ‖w 2 + I • w 3‖ ^ 2

def cliffSum (w : Fin 4 → Spinor) : Spinor :=
  ∑ i, cliff (E4.basis i) (w i)

/-- Combined infinitesimal action of gauge and half connection. -/
def both (T : GaugeAlgebra) (r : ℝ) (v : Spinor) : Spinor :=
  act T v + (-(r/2)) • I • v

lemma both_add (T T' : GaugeAlgebra) (r r' : ℝ) (v : Spinor) :
    both (T + T') (r + r') v = both T r v + both T' r' v := by
  rw [both, both, both, map_add, _root_.add_apply, add_div,
    neg_add, add_smul, add_add_add_comm]

lemma both_zero (T : GaugeAlgebra) (v : Spinor) : both T 0 v = act T v := by simp [both]

lemma both_two (T : GaugeAlgebra) (v : Spinor) :
    both T 2 v = act T v - I • v := by
  rw [both, div_self two_ne_zero, neg_one_smul, sub_eq_add_neg]

def eta : Spinor →L[ℝ] Spinor →L[ℝ] ℝ :=
  (show Spinor →L[ℝ] Spinor →L[ℝ] ℝ from innerSL ℝ).comp
    (I • ContinuousLinearMap.id ℝ Spinor)

lemma eta_eq (v w : Spinor) : eta v w = (inner ℂ v w).im := by
  change ⟪I • v, w⟫ = _
  rw [Spinor.real_inner_eq, inner_smul_left]
  simp

lemma eta_I (v : Spinor) : eta v (I • v) = ‖v‖ ^ 2 := by
  change ⟪I • v, I • v⟫ = _
  rw [real_inner_self_eq_norm_sq, norm_smul, Complex.norm_I, one_mul]

lemma eta_skew (v w : Spinor) : eta v w = -eta w v := by
  rw [eta_eq, eta_eq, ← inner_conj_symm, Complex.conj_im]

lemma skew_eta (v p q : Spinor) :
    skew eta v p q = ‖p‖ ^ 2 + ‖q‖ ^ 2 - ‖p + I • q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Complex.norm_I, one_mul,
    real_inner_comm, skew_linear, eta_skew]
  change _ = _ - (_ + 2 * eta q p + _)
  ring

def delta (B : Spinor → Spinor →L[ℝ] ℝ)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) : ℝ :=
  (skew B v (w 0) (w 1) + skew B v (w 2) (w 3)) + B v (both (F 0) 2 v)

def gamma (B : Spinor → Spinor →L[ℝ] ℂ)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) : ℂ :=
  ((skew B v (w 0) (w 2) - skew B v (w 1) (w 3)) +
    I * (skew B v (w 0) (w 3) + skew B v (w 1) (w 2))) +
  (B v (act (F 1) v) + I * B v (act (F 2) v))

lemma delta_eta (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) :
    delta eta v w F = energy w - qs w - ‖v‖ ^ 2 + ⟪F 0, moment v 0⟫ := by
  rw [delta, skew_eta, skew_eta, both_two, map_sub, eta_I, eta_eq,
    energy, Fin.sum_univ_four, qs, real_inner_comm, inner_moment_zero_im]
  ring

lemma cliffSum_eq (w : Fin 4 → Spinor) :
    cliffSum w = (w 0 + I • w 1) + j (w 2 + I • w 3) := by
  rw [cliffSum, Fin.sum_univ_four, cliff_zero, cliff_one, cliff_two,
    cliff_three, map_add, j_smul, Complex.conj_I, neg_smul, ← add_assoc]

lemma cliffSum_sq (w : Fin 4 → Spinor) :
    qs w - ‖cliffSum w‖ ^ 2 =
      (2 * omega (w 0 + I • w 1) (w 2 + I • w 3)).re := by
  rw [cliffSum_eq, norm_add_sq_real, norm_j, qs, real_inner_comm,
    Spinor.real_inner_eq, ← omega_def, omega_skew, Complex.neg_re,
    two_mul (omega _ _), Complex.add_re]
  ring

lemma gamma_re (B : Spinor → Spinor →L[ℝ] ℂ)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra)
    (hs : ∀ p q, skew B v p q = 2 * omega p q)
    (hA : ∀ T, B v (act T v) = omega v (act T v)) :
    (gamma B v w F).re =
      (qs w - ‖cliffSum w‖ ^ 2) + (⟪F 1, moment v 1⟫ + ⟪F 2, moment v 2⟫) := by
  rw [gamma, Complex.add_re]
  refine congrArg₂ (·+·) ?_ ?_
  · rw [cliffSum_sq]
    congr 1
    simp only [hs, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    linear_combination -2 * omega (w 1) (w 3) * Complex.I_sq
  · rw [hA, hA, real_inner_comm _ (F 1), real_inner_comm _ (F 2),
      inner_moment_one, inner_moment_two]
    simp

lemma delta_lower {C : ℝ} (B : Spinor → Spinor →L[ℝ] ℝ)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra)
    (h : ‖fderiv ℝ B v‖ ≤ C) :
    B v (act (F 0) v - I • v) ≤ delta B v w F + C * energy w := by
  rw [delta, both_two, energy, Fin.sum_univ_four, add_assoc (_ + _) (‖w 2‖ ^ 2),
    mul_add]
  have hh (p q : Spinor) : -skew B v p q ≤ C * (‖p‖ ^ 2 + ‖q‖ ^ 2) :=
    (neg_le_abs _).trans (norm_skew_le h p q)
  linear_combination hh (w 0) (w 1) + hh (w 2) (w 3)

/-! Matching the connection equation right-hand sides after taking self-dual components components. -/

lemma rhs_sum_delta (B : Spinor → Spinor →L[ℝ] ℝ)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra)
    {G01 G23 : GaugeAlgebra} (h : F 0 = G01 + G23) :
    rhs B v (w 0) (w 1) (both G01 1 v) +
    rhs B v (w 2) (w 3) (both G23 1 v) = delta B v w F := by
  rw [delta, h, ← one_add_one_eq_two (R := ℝ), both_add, map_add, rhs, rhs,
    add_add_add_comm]

lemma rhs_sum_gamma (B : Spinor → Spinor →L[ℝ] ℂ)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra)
    {G02 G13 G03 G12 : GaugeAlgebra}
    (h : F 1 = G02 - G13) (h' : F 2 = G03 + G12) :
    (rhs B v (w 0) (w 2) (both G02 0 v) -
     rhs B v (w 1) (w 3) (both G13 0 v)) +
    I * (rhs B v (w 0) (w 3) (both G03 0 v) +
         rhs B v (w 1) (w 2) (both G12 0 v)) = gamma B v w F := by
  rw [gamma, h, h']
  simp only [rhs, both_zero, map_sub, map_add, _root_.add_apply, _root_.sub_apply]
  ring

end Yamabe.Monopole.Defect.PointwiseIdentity

end
end OAI

namespace OAI

/-!
Gauge and phase equivariance of the currents, including the resulting
infinitesimal equivariance used in the exterior derivative calculation.
-/

set_option autoImplicit false

@[expose] public noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity

open Spinor
open Complex (I)
open scoped ContDiff ComplexConjugate

class InfinitesimalGaugePaths : Prop where
  path (T : GaugeAlgebra) : ∃ g : ℝ → CoveringGaugeGroup, g 0 = 1 ∧ ∀ v,
    HasDerivAt (fun t => gaugeLift0 (g t) v) (act T v) 0

structure NaturalReal (B : Spinor → Spinor →L[ℝ] ℝ) : Prop where
  smooth : ContDiff ℝ ∞ B
  gauge g v w : B (gaugeLift0 g v) (gaugeLift0 g w) = B v w
  phase (z : Circle) v w : B ((z : ℂ) • v) ((z : ℂ) • w) = B v w
  anti v w : B (j v) (j w) = -B v w

structure NaturalComplex (B : Spinor → Spinor →L[ℝ] ℂ) : Prop where
  smooth : ContDiff ℝ ∞ B
  gauge g v w : B (gaugeLift0 g v) (gaugeLift0 g w) = B v w
  phase (z : Circle) v w :
    B ((z : ℂ) • v) ((z : ℂ) • w) = (z : ℂ)^2 * B v w
  anti v w : B (j v) (j w) = conj (B v w)

private lemma phasePath (r : ℝ) :
    ∃ z : ℝ → Circle, (z 0 : ℂ) = 1 ∧
      HasDerivAt (fun t => (z t : ℂ)) ((↑(-(r/2)) : ℂ)*I) 0 := by
  refine ⟨fun t => Circle.exp (t * (-(r/2))), by simp, ?_⟩
  simp only [Circle.coe_exp]
  simpa using
    ((((hasDerivAt_id' 0).mul_const (-(r/2))).ofReal_comp).mul_const I).cexp

private lemma bothPath [InfinitesimalGaugePaths] (T : GaugeAlgebra) (r : ℝ) :
    ∃ (z : ℝ → Circle) (g : ℝ → CoveringGaugeGroup),
      let a t v := (z t : ℂ) • gaugeLift0 (g t) v
      (∀ v, a 0 v = v) ∧
      (∀ v, HasDerivAt (fun t => a t v) (both T r v) 0) ∧
      HasDerivAt (fun t => (z t : ℂ)^2) (-I*r) 0 := by
  obtain ⟨z, hz, dz⟩ := phasePath r
  obtain ⟨g, hg, dg⟩ := InfinitesimalGaugePaths.path T
  refine ⟨z, g, ?_, ?_, ?_⟩
  · intro v; simp only [hz, hg, one_smul, map_one]; rfl
  · intro v
    simpa only [hz, hg, one_smul, map_one,
      mul_smul, Complex.coe_smul, both] using! dz.smul (dg v)
  · have h := dz.fun_pow 2
    rw [hz] at h
    apply h.congr_deriv
    push_cast
    ring

lemma NaturalReal.infEq [InfinitesimalGaugePaths] {B : Spinor → Spinor →L[ℝ] ℝ}
    (hB : NaturalReal B) (T : GaugeAlgebra) (r : ℝ) :
    InfinitesimallyEquivariant B (both T r) (fun _ => 0) := by
  obtain ⟨z, g, ha, da, _⟩ := bothPath T r
  refine InfinitesimallyEquivariant.of_path hB.smooth _ (fun _ y => y) ha da (fun _ => hasDerivAt_const ..) ?_
  intro t v w
  simp only [hB.phase, hB.gauge]

lemma NaturalComplex.infEq [InfinitesimalGaugePaths] {B : Spinor → Spinor →L[ℝ] ℂ}
    (hB : NaturalComplex B) (T : GaugeAlgebra) (r : ℝ) :
    InfinitesimallyEquivariant B (both T r) (fun y => -I * r * y) := by
  obtain ⟨z, g, ha, da, dz⟩ := bothPath T r
  refine InfinitesimallyEquivariant.of_path hB.smooth _ (fun t y => (z t : ℂ)^2 * y) ha da dz.mul_const ?_
  intro t v w
  simp only [hB.phase, hB.gauge]

lemma eta_natural : NaturalReal eta where
  smooth := eta.contDiff
  gauge g v w := by rw [eta_eq, eta_eq, inner_gaugeLift0]
  phase z v w := by
    rw [eta_eq, eta_eq, inner_smul_left, inner_smul_right, ← mul_assoc,
      Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow, one_mul]
  anti v w := by
    rw [eta_eq, eta_eq, inner_j_j, ← inner_conj_symm, Complex.conj_im]

def om : Spinor →L[ℝ] Spinor →L[ℝ] ℂ :=
  (ContinuousLinearMap.restrictScalarsL ℂ Spinor ℂ ℝ ℝ).comp (omega.restrictScalars ℝ)

def tau (φ : Spinor → ℂ) (v : Spinor) : Spinor →L[ℝ] ℂ :=
  om v - fderiv ℝ φ v

structure NaturalPhi (φ : Spinor → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  gauge g v : φ (gaugeLift0 g v) = φ v
  phase (z : Circle) v : φ ((z : ℂ) • v) = (z : ℂ)^2 * φ v
  anti v : φ (j v) = conj (φ v)

variable {φ : Spinor → ℂ}

lemma tau_eq (v w : Spinor) : tau φ v w = omega v w - fderiv ℝ φ v w := rfl

lemma tau_natural (h : NaturalPhi φ) : NaturalComplex (tau φ) where
  smooth := om.contDiff.sub (contDiff_infty_iff_fderiv.mp h.smooth).2
  gauge g v w := by
    rw [tau_eq, tau_eq]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [omega_def, omega_def, ← gaugeLift0_j, inner_gaugeLift0]
    · exact df_equiv h.smooth (gaugeLift0 g).toContinuousLinearMap
        (ContinuousLinearMap.id ℝ ℂ) (h.gauge g) v w
  phase z v w := by
    rw [tau_eq, tau_eq, mul_sub]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [map_smul, map_smul, _root_.smul_apply, smul_smul, smul_eq_mul, sq]
    · exact df_equiv h.smooth ((z : ℂ) • ContinuousLinearMap.id ℝ Spinor)
        ((z : ℂ)^2 • ContinuousLinearMap.id ℝ ℂ) (h.phase z) v w
  anti v w := by
    rw [tau_eq, tau_eq, map_sub, omega_j_j]
    congr 1
    exact df_equiv h.smooth j Complex.conjCLE.toContinuousLinearMap h.anti v w

lemma skew_tau (h : NaturalPhi φ) (v p q : Spinor) :
    skew (tau φ) v p q = 2 * omega p q := by
  unfold tau
  rw [skew_sub_df om.contDiff h.smooth, skew_linear]
  change omega p q - omega q p = _
  rw [omega_skew q p, sub_neg_eq_add, two_mul]

lemma tau_act [InfinitesimalGaugePaths] (h : NaturalPhi φ) (v : Spinor) (T : GaugeAlgebra) :
    tau φ v (act T v) = omega v (act T v) := by
  obtain ⟨g, hg, dg⟩ := InfinitesimalGaugePaths.path T
  rw [tau_eq, df_zero h.smooth _ _ (fun t => gaugeLift0 (g t) v) _ (dg v)
    (fun t => h.gauge ..), sub_zero]
  simp only [hg, map_one]
  rfl

end Yamabe.Monopole.Defect.PointwiseIdentity

end

end OAI
