module
public import OAI.Yamabe.Monopole.OrbitSharp
public import OAI.Yamabe.Monopole.OrbitDefs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp

namespace OAI

/-! # Finishing the orbit classification: gauge freedom controls all phases -/

@[expose] public noncomputable section
namespace Yamabe.Monopole.Orbit

open Yamabe.MomentMap
open Yamabe.MomentMap.Stabilizer
open Yamabe.MomentMap.Calibration
open scoped ComplexConjugate

/-! The singular-support equations and the two singular representatives. -/

section

private theorem norm_sing (k : Fin 2) (f g h l : ℂ) :
    normSq (singular k f g h l) = f.normSq + g.normSq + h.normSq + l.normSq := by
  fin_cases k <;> simp [norm_expansion, sqP, sqS, P, Q, x, u, y, v, singular] <;> ring

private theorem om_sing (k : Fin 2) (f g h l : ℂ) (T : LieCoordinates) :
    omega (singular k f g h l) (act T (singular k f g h l)) =
      2 * lower T 1 * (Real.sqrt 2 * h * l - f * g) := by
  fin_cases k <;>
    simp [omega_expansion, P, Q, triA, triB, det, mixed, wedge, cross, x, u, y, v, singular, sym] <;> ring

private theorem pair_sing (k : Fin 2) (f g h l : ℂ) (T : LieCoordinates) :
    pairing (singular k f g h l) (act T (singular k f g h l)) =
      diagonalCoefficient T 0 * (f.normSq - g.normSq + h.normSq - l.normSq : ℝ) +
      diagonalCoefficient T 1 * (f.normSq + g.normSq + 2*h.normSq : ℝ) +
      diagonalCoefficient T 2 * (g.normSq - f.normSq : ℝ) +
      sign k * circle T * (h.normSq - l.normSq : ℝ) := by
  fin_cases k <;>
    simp [pairing, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
      act, doublet, triplet, singular, sign, ← Complex.mul_conj] <;>
    ring

private theorem sigma_sq : CalibratedOrbit.sigma ^ 2 = 1 - Real.sqrt 2 / 2 := by
  exact Real.sq_sqrt (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])

private theorem tau_sq : CalibratedOrbit.tau ^ 2 = (Real.sqrt 2 - 1)/2 := by
  exact Real.sq_sqrt (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2])

theorem sigma_pos : 0 < CalibratedOrbit.sigma :=
  Real.sqrt_pos.mpr (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])

theorem tau_pos : 0 < CalibratedOrbit.tau :=
  Real.sqrt_pos.mpr (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2])

theorem singular_data {k : Fin 2} {f g h l : ℂ}
    (hc : constrained (singular k f g h l)) (hn : normSq (singular k f g h l) = 1) :
    f * g = Real.sqrt 2 * h * l ∧
    f.normSq = CalibratedOrbit.sigma ^ 2 ∧ g.normSq = CalibratedOrbit.sigma ^ 2 ∧
    h.normSq = CalibratedOrbit.tau ^ 2 ∧ l.normSq = CalibratedOrbit.tau ^ 2 := by
  have he := omega_constrained hc (direction (.inl (1, 2)))
  simp [om_sing, lower, direction] at he
  rw [sub_eq_zero] at he
  have hC : g.normSq = f.normSq := by
    have := value_vanish hc (.inl (2, 0)) (by simp [isB])
    simpa [value, pair_sing, diagonalCoefficient, direction, circle, sub_eq_zero] using this
  have hD : h.normSq = l.normSq := by
    have := value_vanish hc (.inr ()) (by simp [isB])
    fin_cases k
    · simpa [value, pair_sing, diagonalCoefficient, direction, circle, sign, sub_eq_zero] using this
    · symm; simpa [value, pair_sing, diagonalCoefficient, direction, circle, sign, sub_eq_zero] using this
  have hp := congrArg Complex.normSq he
  simp only [map_mul, Complex.normSq_ofReal, hC, hD] at hp
  have hu : f.normSq = Real.sqrt 2 * l.normSq := by
    apply (sq_eq_sq₀ (Complex.normSq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Complex.normSq_nonneg _))).mp
    linear_combination -hp
  rw [norm_sing, hC, hD, hu] at hn
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hl : l.normSq = (Real.sqrt 2 - 1)/2 := by
    linear_combination (Real.sqrt 2 - 1)/2 * hn - l.normSq * rt
  refine ⟨he.symm, ?_⟩
  rw [sigma_sq, tau_sq, hC, hD, hu, hl]
  exact ⟨by linear_combination rt/2, by linear_combination rt/2, rfl, rfl⟩

theorem sigma_tau :
    (CalibratedOrbit.sigma : ℂ) ^ 2 = Real.sqrt 2 * (CalibratedOrbit.tau : ℂ) ^ 2 := by
  have h : CalibratedOrbit.sigma ^ 2 = Real.sqrt 2 * CalibratedOrbit.tau ^ 2 := by
    rw [sigma_sq, tau_sq]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact_mod_cast h

private theorem calibrated_singular (k : Fin 2) :
    calibrated (singular k CalibratedOrbit.sigma CalibratedOrbit.sigma CalibratedOrbit.tau CalibratedOrbit.tau) := by
  have s : Complex.normSq (CalibratedOrbit.sigma : ℂ) = 1 - Real.sqrt 2 / 2 := by
    rw [Complex.normSq_ofReal, ← sq, sigma_sq]
  have t : Complex.normSq (CalibratedOrbit.tau : ℂ) = (Real.sqrt 2 - 1)/2 := by
    rw [Complex.normSq_ofReal, ← sq, tau_sq]
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [norm_sing, s, t]
    ring
  · rw [realMoment, pair_sing, s, t, generator_diag]
    split_ifs <;> ring_nf <;> simp
  · rw [n_eq_zero, om_sing, mul_assoc (Real.sqrt 2 : ℂ), ← sq, ← sigma_tau]; ring

theorem regular_momentCoordinates : CalibratedOrbit.regular = referenceVector := by
  funext i
  rcases i with ⟨a, b, c⟩|⟨a, b, c⟩ <;> simp [CalibratedOrbit.regular, referenceVector, regular, CalibratedOrbit.kappa, kappa]

theorem singular_momentCoordinates (k : Fin 2) :
    CalibratedOrbit.singular k = singular k CalibratedOrbit.sigma CalibratedOrbit.sigma CalibratedOrbit.tau CalibratedOrbit.tau := by
  funext i
  rcases i with ⟨a, b, c⟩|⟨a, b, c⟩
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  · rfl

theorem calibrated_coord (i : CalibratedOrbit) : calibrated i.coord := by
  cases i
  · rw [CalibratedOrbit.coord, regular_momentCoordinates]; exact calibrated_star
  · rw [CalibratedOrbit.coord, singular_momentCoordinates]; exact calibrated_singular _
  · rw [CalibratedOrbit.coord, singular_momentCoordinates]; exact calibrated_singular _

end

/-! The occupied phases in a regular or singular support can be
matched by a diagonal gauge transformation. -/

section

def phased (d : DiagonalTorus) (z : CoefficientSpace) (i : Weight) : ℂ := ↑(Weight.char i d) * z i

theorem phased_regular (a b c d : Circle) (f g u s l t : ℂ) :
    phased ![a, b, c, d] (regular f g u s l t) =
      regular ((a:ℂ) * (b:ℂ)⁻¹ * c * f) ((a:ℂ) * b * (c:ℂ)⁻¹ * g)
      ((a:ℂ) * d * u) ((a:ℂ)⁻¹ * (b:ℂ)^2 * d * s)
      ((a:ℂ) * (d:ℂ)⁻¹ * l) ((a:ℂ)⁻¹ * (b:ℂ)^2 * (d:ℂ)⁻¹ * t) := by
  funext i
  rcases i with ⟨p, q, r⟩|⟨p, q, r⟩ <;> fin_cases p <;> fin_cases q <;> fin_cases r <;>
    simp [phased, regular] <;>
    simp [Weight.char, Weight.coeff, DiagonalTorus.pairing, Fin.prod_univ_four, zpow_ofNat]

theorem phased_singular (a b c d : Circle) (k : Fin 2) (f g h l : ℂ) :
    phased ![a, b, c, if k=0 then d else d⁻¹] (singular k f g h l) =
      singular k ((a:ℂ) * b * (c:ℂ)⁻¹ * f) ((a:ℂ)⁻¹ * b * c * g)
        ((a:ℂ) * (b:ℂ)^2 * d * h) ((a:ℂ)⁻¹ * (d:ℂ)⁻¹ * l) := by
  funext i
  rcases i with ⟨p, q, r⟩|⟨p, q, r⟩
  · fin_cases p <;> fin_cases q <;> fin_cases r <;>
      simp [phased, singular] <;>
      simp [Weight.char, Weight.coeff, DiagonalTorus.pairing, Fin.prod_univ_four, zpow_ofNat]
  · fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases k <;>
      simp [phased, singular] <;>
      simp [Weight.char, Weight.coeff, DiagonalTorus.pairing, Fin.prod_univ_four, zpow_ofNat]

private theorem unit_phase {x y : ℂ} (h : x.normSq = y.normSq) (hy : y ≠ 0) :
    ∃ z : Circle, x = z*y := by
  have hu : Complex.normSq (x/y) = 1 := by
    rw [map_div₀, h, div_self]
    exact mt Complex.normSq_eq_zero.mp hy
  refine ⟨⟨x/y, ?_⟩, (div_mul_cancel₀ _ hy).symm⟩
  change dist (x/y) 0 = 1
  rw [dist_zero_right, Complex.norm_def, hu]
  exact Real.sqrt_one

private theorem root (x : Circle) : ∃ y : Circle, (x:ℂ) = (y:ℂ)^2 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective x
  refine ⟨Circle.exp (t/2), ?_⟩
  rw [sq, ← Circle.coe_mul, ← Circle.exp_add, add_halves]

private theorem four (F G U S : Circle) :
    ∃ a b c d : Circle, (F:ℂ) = (a:ℂ) * (b:ℂ)⁻¹ * c ∧
    (G:ℂ) = (a:ℂ) * b * (c:ℂ)⁻¹ ∧ (U:ℂ) = (a:ℂ) * d ∧
    (S:ℂ) = (a:ℂ)⁻¹ * (b:ℂ)^2 * d := by
  obtain ⟨a, ha⟩ := root (F*G)
  let d := a⁻¹ * U
  obtain ⟨b, hb⟩ := root (S*a*d⁻¹)
  refine ⟨a, b, a⁻¹*b*F, d, ?_, ?_, ?_, ?_⟩
  · push_cast; field_simp
  · push_cast at ha ⊢
    field_simp
    linear_combination ha
  · unfold d; push_cast; field_simp
  · rw [← hb]; push_cast; field_simp

theorem regular_phase {f g p q r s : ℂ} (h : calibrated (regular f g p q r s)) :
    ∃ d, regular f g p q r s = phased d CalibratedOrbit.regularOrbit.coord := by
  rcases (regular_iff ..).mp h with ⟨hfg, hps, hf, hg, hp, hq, _⟩
  have hk : kappa ≠ 0 := by unfold kappa; norm_num
  have h2 : (1/2 : ℂ).normSq = 1/4 := by norm_num [Complex.normSq_apply]
  obtain ⟨F, hF⟩ := unit_phase (hf.trans kappa_normSq.symm) hk
  obtain ⟨G, hG⟩ := unit_phase (hg.trans kappa_normSq.symm) hk
  obtain ⟨P, hP⟩ := unit_phase (hp.trans kappa_normSq.symm) hk
  obtain ⟨S, hS⟩ := unit_phase (hq.trans h2.symm) (by norm_num)
  obtain ⟨a, b, c, d, hf, hg, hp, hs⟩ := four F G P S
  rw [hf] at hF; rw [hg] at hG; rw [hp] at hP; rw [hs] at hS
  have hn : p ≠ 0 := by rw [hP]; simp [hk]
  have hr : r = (a:ℂ)*(d:ℂ)⁻¹*(-kappa) := by
    apply mul_left_cancel₀ hn
    rw [eq_neg_of_add_eq_zero_right hfg, hF, hG, hP]
    field_simp
  refine ⟨![a, b, c, d], ?_⟩
  rw [CalibratedOrbit.coord, regular_momentCoordinates, referenceVector, phased_regular, ← hF, ← hG, ← hP, ← hS, ← hr]
  congr 1
  apply mul_left_cancel₀ hn
  rw [eq_neg_of_add_eq_zero_left hps, hr, hS, hP]
  field_simp

private theorem three (F G H : Circle) :
    ∃ b c d : Circle, (F:ℂ) = (b:ℂ)*(c:ℂ)⁻¹ ∧
    (G:ℂ) = (b:ℂ)*c ∧ (H:ℂ) = (b:ℂ)^2*d := by
  obtain ⟨b, hb⟩ := root (F*G)
  push_cast at hb
  refine ⟨b, b⁻¹*G, (b^2)⁻¹*H, ?_, ?_, ?_⟩
  · push_cast; field_simp; exact hb
  · push_cast; field_simp
  · push_cast; field_simp

theorem singular_phase {k : Fin 2} {f g h l : ℂ}
    (hc : constrained (singular k f g h l)) (hn : normSq (singular k f g h l) = 1) :
    ∃ d, singular k f g h l = phased d (CalibratedOrbit.singular k) := by
  rcases singular_data hc hn with ⟨he, hf, hg, hh, _⟩
  rw [sq, ← Complex.normSq_ofReal] at hf hg hh
  have hs : (CalibratedOrbit.sigma : ℂ) ≠ 0 := by exact_mod_cast sigma_pos.ne'
  have ht : (CalibratedOrbit.tau : ℂ) ≠ 0 := by exact_mod_cast tau_pos.ne'
  obtain ⟨F, hF⟩ := unit_phase hf hs
  obtain ⟨G, hG⟩ := unit_phase hg hs
  obtain ⟨H, hH⟩ := unit_phase hh ht
  obtain ⟨b, c, d, hf, hg, hh⟩ := three F G H
  rw [hf] at hF; rw [hg] at hG; rw [hh] at hH
  have h0 : (Real.sqrt 2 : ℂ)*h ≠ 0 := by rw [hH]; simp [ht]
  refine ⟨![1, b, c, if k=0 then d else d⁻¹], ?_⟩
  rw [singular_momentCoordinates, phased_singular]
  simp only [Circle.coe_one, inv_one, one_mul, ← hF, ← hG, ← hH]
  congr 1
  apply mul_left_cancel₀ h0
  rw [← he, hF, hG, hH]
  field_simp
  exact sigma_tau

theorem equality {z : CoefficientSpace} (hc : constrained z) (hn : normSq z = 1)
    (hb : bNormSq z = 1) :
    ∃ (i : CalibratedOrbit) (d : DiagonalTorus), RotationEquivalent z (phased d i.coord) := by
  obtain ⟨w, t, h⟩ := equality_support hc hn hb
  rcases h with ⟨hw, f, g, p, q, r, s, rfl⟩|⟨k, f, g, h, l, rfl⟩
  · obtain ⟨d, hd⟩ := regular_phase hw
    rw [hd] at t
    exact ⟨_, _, t⟩
  · obtain ⟨d, hd⟩ := singular_phase (t.moments hc).1 (t.norm.trans hn)
    rw [hd] at t
    fin_cases k
    · exact ⟨.plus, d, t⟩
    · exact ⟨.minus, d, t⟩

end

/-! Diagonal computation used for freeness. -/

section

private theorem signs (z : Circle) (h : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have hz := congrArg ((↑) : Circle → ℂ) h
  push_cast at hz
  rcases sq_eq_one_iff.mp hz with h'|h'
  · left; exact Circle.ext (by simpa using h')
  · right; exact Circle.ext (by simpa using h')

theorem phased_fixed (d : DiagonalTorus)
    (h : phased d CalibratedOrbit.regularOrbit.coord = CalibratedOrbit.regularOrbit.coord) :
    ∃ a b : Circle, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ d = ![a, b, a*b, a] := by
  have hw (w : Weight) (hne : CalibratedOrbit.regularOrbit.coord w ≠ 0) : w.char d = 1 := by
    apply Circle.ext
    apply mul_right_cancel₀ hne
    rw [Circle.coe_one, one_mul]
    exact congrFun h w
  have hp := hw (.inr (0, 1, 0)) (by norm_num [CalibratedOrbit.coord, CalibratedOrbit.regular, CalibratedOrbit.kappa])
  have hq := hw (.inr (0, 1, 1)) (by norm_num [CalibratedOrbit.coord, CalibratedOrbit.regular, CalibratedOrbit.kappa])
  have hr := hw (.inr (1, 0, 0)) (by norm_num [CalibratedOrbit.coord, CalibratedOrbit.regular])
  have ht := hw (.inl (0, 0, 1)) (by norm_num [CalibratedOrbit.coord, CalibratedOrbit.regular, CalibratedOrbit.kappa])
  simp [Weight.char, Weight.coeff, DiagonalTorus.pairing, Fin.prod_univ_four, mul_inv_eq_one] at hp hq hr ht
  rw [← hq] at hp hr
  have hb : d 1 ^ 2 = 1 := by
    rw [mul_comm (d 0)⁻¹, mul_assoc, inv_mul_cancel, mul_one] at hr
    exact hr
  refine ⟨d 0, d 1, signs _ (by rw [sq, hp]), signs _ hb, ?_⟩
  funext k; fin_cases k
  · rfl
  · rfl
  · exact ht.symm
  · exact hq.symm

end

end Yamabe.Monopole.Orbit
end

end OAI
