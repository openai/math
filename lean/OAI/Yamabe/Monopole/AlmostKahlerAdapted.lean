module

public import OAI.Yamabe.Monopole.AlmostKahlerAdaptedDef
public import OAI.Yamabe.Monopole.SpinCore
public import OAI.Yamabe.Monopole.TorusCartan
import OAI.Yamabe.Monopole.AlmostKahlerTorsion

namespace OAI

/-!
# Adapted rotations

The axis-pair in the twisted almost-Kähler data singles out a Pin ambiguity in the positive
spin group. A quaternion calculation gives the phase and sign transitions.
-/

set_option autoImplicit false

public section

namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

section Basic

theorem inv_mat (r : SO4) : (SO4.mat r).IsInvertible :=
  ⟨(SO4.val r).toContinuousLinearEquiv, rfl⟩

@[simp] theorem inFrame_one (θ : E →L[ℝ] E4) : inFrame θ 1 = θ := by
  simp only [inFrame, inv_one, map_one]; rfl

theorem inFrame_rotate (θ : E →L[ℝ] E4) (k r : SO4) :
    inFrame (SO4.mat k ∘L θ) (k * r) = inFrame θ r := by
  simp only [inFrame, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_rev, inv_mul_cancel_right]

theorem inFrame_transition (θ : E →L[ℝ] E4) (r s : SO4) :
    inFrame θ s = SO4.mat (s⁻¹ * r) ∘L inFrame θ r := by
  simp only [inFrame, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_cancel_right]

variable {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4} {r : SO4}

theorem inv_inFrame (hθ : θ.IsInvertible) (r : SO4) :
    (inFrame θ r).IsInvertible := (inv_mat _).comp hθ

theorem Adapted.rotate (hr : Adapted a θ r) (k : SO4) :
    Adapted a (SO4.mat k ∘L θ) (k * r) := by
  rwa [Adapted, inFrame_rotate]

theorem Regular.rotate (h : Regular a θ) (k : SO4) :
    Regular a (SO4.mat k ∘L θ) := by
  obtain ⟨r, hr⟩ := h.pair
  exact ⟨(inv_mat _).comp h.inv, k * r, by rwa [inFrame_rotate]⟩

theorem Regular.adapted (h : Regular a θ) : Adapted a θ (a.adapt θ) := by
  apply Classical.epsilon_spec
  obtain ⟨r, hr⟩ := h.pair
  refine ⟨r, ?_⟩
  rw [Adapted, hr]
  exact Set.mem_insert ..

theorem Regular.axis (h : Regular a θ) (hr : Adapted a θ r) :
    a.axis = {omega (inFrame θ r), -omega (inFrame θ r)} := by
  obtain ⟨s, hs⟩ := h.pair
  rw [Adapted, hs, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with he|he
  · rwa [he]
  · rwa [he, neg_neg, Set.pair_comm]

theorem Adapted.pull (hr : Adapted a θ r) (L : F →L[ℝ] E) :
    Adapted (pull L a) (θ ∘L L) r := by
  rw [Adapted, axis_pull]
  exact ⟨_, hr, (omega_comp _ _).symm⟩

theorem adapted_pull_iff {L : F →L[ℝ] E} (hL : L.IsInvertible) :
    Adapted (pull L a) (θ ∘L L) r ↔ Adapted a θ r := by
  refine ⟨fun h => ?_, fun h => h.pull L⟩
  have hp := h.pull L.inverse
  rwa [← pull_comp, ContinuousLinearMap.comp_assoc,
    show L ∘L L.inverse = .id ℝ E from ContinuousLinearMap.ext hL.self_apply_inverse,
    pull_id, ContinuousLinearMap.comp_id] at hp

theorem adapt_pull (L : F →L[ℝ] E) (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4)
    (hL : L.IsInvertible) :
    adapt (pull L a) (θ ∘L L) = adapt a θ := by
  have h : Adapted (pull L a) (θ ∘L L) = Adapted a θ :=
    funext fun _ => propext (adapted_pull_iff hL)
  rw [adapt, adapt, h]

theorem Regular.pull (h : Regular a θ) (L : F →L[ℝ] E) (hL : L.IsInvertible) :
    Regular (pull L a) (θ ∘L L) := by
  obtain ⟨r, hr⟩ := h.pair
  refine ⟨h.inv.comp hL, r, ?_⟩
  rw [axis_pull, hr, Set.image_insert_eq, Set.image_singleton,
    show inFrame (θ ∘L L) r = inFrame θ r ∘L L from rfl, omega_comp]
  rfl

end Basic

open scoped Quaternion ComplexConjugate
open Complex (I)
open E4 (quat)
open ImaginaryQuaternion (Z)

variable (θ : E →L[ℝ] E4)

theorem omega_quat (v : Fin 2 → E) :
    omega θ v = (star (quat (θ (v 0))) * quat (θ (v 1))).imI := by
  rw [omega_apply]
  simp
  ring

theorem beta_quat (v : Fin 2 → E) :
    beta θ v = let q := star (quat (θ (v 0))) * quat (θ (v 1)); q.imJ - I * q.imK := by
  rw [beta_apply]
  apply Complex.ext <;> simp <;> ring

local notation:max "rot " t:arg => SO4.mat (Spin4.coverHom t)

private theorem rotated_quat (t : Spin4) (x y : E) :
    star (quat ((rot t ∘L θ) x)) * quat ((rot t ∘L θ) y) =
    t.1 * (star (quat (θ x)) * quat (θ y)) * star (t.1 : ℍ) := by
  simp only [ContinuousLinearMap.comp_apply, SO4.mat_apply, Spin4.quat_coverHom,
    star_mul, star_star, mul_assoc]
  rw [← mul_assoc (star (t.2 : ℍ)), Sp1.star_mul_self, one_mul]

private theorem omega_test (hθ : θ.IsInvertible) (t : Spin4) (c : ℝ) (hc : |c| = 1)
    (h : omega (rot t ∘L θ) = c • omega θ) : Sp1.ad t.1 Z = c • Z := by
  have hval : (Sp1.ad t.1 Z) 0 = c := by
    have htest := DFunLike.congr_fun h
      ![θ.inverse (quat.symm 1), θ.inverse (quat.symm (ImaginaryQuaternion.quat Z))]
    rw [omega_quat, rotated_quat, ContinuousAlternatingMap.smul_apply, omega_quat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      hθ.self_apply_inverse, hθ.self_apply_inverse, quat.apply_symm_apply, quat.apply_symm_apply,
      star_one, one_mul, ← Sp1.quat_ad] at htest
    simpa [Z] using htest
  have hZ : inner ℝ (Sp1.ad t.1 Z) Z = c := by
    simpa [ImaginaryQuaternion.inner_def, Fin.sum_univ_three, Z] using hval
  have hn : ‖Z‖ = 1 := by simp [Z]
  have hc2 : c * c = 1 := by rw [← pow_two, ← sq_abs, hc, one_pow]
  have hip : inner ℝ (Sp1.ad t.1 Z) (c • Z) = ‖Sp1.ad t.1 Z‖ * ‖c • Z‖ := by
    simp [inner_smul_right, hZ, hc2, hn, norm_smul, hc]
  simpa [hn, norm_smul, hc] using inner_eq_norm_mul_iff_real.mp hip

theorem rotate_diag (t : Spin4) (z : Circle) (ht : t.1 = Sp1.diag z) :
    omega (rot t ∘L θ) = omega θ ∧
    beta (rot t ∘L θ) = (conj (z : ℂ) ^ 2) • beta θ := by
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; simp
  constructor
  · ext v
    rw [omega_quat, omega_quat, rotated_quat, ht]
    generalize star _ * quat _ = q
    simp
    linear_combination q.imI * hz
  · ext v : 1
    rw [beta_quat, ContinuousAlternatingMap.smul_apply, beta_quat, rotated_quat, ht]
    generalize star _ * quat _ = q
    apply Complex.ext <;> simp [sq] <;> ring

theorem rotate_conj (t : Spin4) (z : Circle) (ht : t.1 = Sp1.diag z * Sp1.j) :
    omega (rot t ∘L θ) = -omega θ ∧
    beta (rot t ∘L θ) = (conj (z : ℂ) ^ 2) • bar (beta θ) := by
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; simp
  constructor
  · ext v
    rw [omega_quat, ContinuousAlternatingMap.neg_apply, omega_quat, rotated_quat, ht]
    generalize star _ * quat _ = q
    simp [ImaginaryQuaternion.Y]
    linear_combination (-q.imI) * hz
  · ext v : 1
    rw [beta_quat, ContinuousAlternatingMap.smul_apply, bar_apply, beta_quat, rotated_quat, ht]
    generalize star _ * quat _ = q
    apply Complex.ext <;> simp [sq, ImaginaryQuaternion.Y] <;> ring

theorem omega_rotate_iff (hθ : θ.IsInvertible) (t : Spin4) :
    omega (rot t ∘L θ) = omega θ ↔ Sp1.ad t.1 Z = Z := by
  constructor
  · intro h
    simpa using omega_test θ hθ t 1 (by simp) (by rwa [one_smul])
  · rw [Sp1.ad_Z_eq_iff]
    rintro ⟨z,hz⟩
    exact (rotate_diag θ t z hz.symm).1

theorem omega_rotate_neg_iff (hθ : θ.IsInvertible) (t : Spin4) :
    omega (rot t ∘L θ) = -omega θ ↔ Sp1.ad t.1 Z = -Z := by
  constructor
  · intro h
    simpa using omega_test θ hθ t (-1) (by simp) (by rwa [neg_one_smul])
  · rw [Sp1.ad_Z_neg_iff]
    rintro ⟨z,hz⟩
    exact (rotate_conj θ t z hz).1

variable {θ} {a : TwistedAlmostKahler E} {r s : SO4}

/-- Given an adapted frame r, another frame s is adapted iff
the transition s⁻¹ r lifts with positive-spin component in Pin(2). -/
theorem Regular.adapted_iff (h : Regular a θ) (hr : Adapted a θ r)
    (t : Spin4) (ht : Spin4.coverHom t = s⁻¹ * r) :
    Adapted a θ s ↔ t.1.Pin2 := by
  have hi := inv_inFrame h.inv r
  rw [Adapted, h.axis hr, inFrame_transition θ r s, ← ht, Set.mem_insert_iff,
    Set.mem_singleton_iff, omega_rotate_iff _ hi, omega_rotate_neg_iff _ hi]
  rfl

theorem Regular.adapted_mul_iff (h : Regular a θ) (hr : Adapted a θ r) (t : Spin4) :
    Adapted a θ (r * Spin4.coverHom t) ↔ t.1.Pin2 := by
  rw [h.adapted_iff hr t⁻¹ (by simp)]
  exact ⟨fun h' => by simpa using h'.inv, fun h' => h'.inv⟩

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI
