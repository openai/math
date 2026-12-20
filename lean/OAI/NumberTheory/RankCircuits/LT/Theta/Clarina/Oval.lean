module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import OAI.NumberTheory.RankCircuits.LT.Amp.Group
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Filter Topology XL.Auto GL2
open scoped Real ComplexConjugate ComplexOrder
namespace Theta.Clarina


def e : AddChar ℂ ℂ where
  toFun z := Complex.exp (z.re * (4 * π * Complex.I))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    simp [add_mul,Complex.exp_add]

lemma e_def (z : ℂ) : e z = Complex.exp (z.re * (4 * π * Complex.I)) := rfl

@[fun_prop] lemma continuous_e : Continuous e := by
  change Continuous (fun z : ℂ => Complex.exp (z.re * (4 * π * Complex.I)))
  fun_prop

lemma norm_e (z : ℂ) : ‖e z‖ = 1 := by simp [e_def, Complex.norm_exp]

def G (x : ℝ) : ℝ := Real.exp (-2 * π * x)

@[fun_prop] lemma continuous_G : Continuous G := by unfold G; fun_prop

lemma G_pos (x : ℝ) : 0 < G x := Real.exp_pos _

lemma G_add (x y : ℝ) : G (x+y) = G x * G y := by rw [G,mul_add,Real.exp_add]; rfl

lemma G_antitone : Antitone G :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by have := Real.pi_pos; linarith))

open scoped FourierTransform

lemma wave_mathlib (f : ℂ → ℂ) (s : ℂ) :
    (∫ y, e (s*y) * f y) = 𝓕 f (-2 * conj s) := by
  rw [Real.fourier_eq']
  congr 1
  funext y
  rw [e_def,smul_eq_mul]
  congr 2
  norm_num [Complex.inner, Complex.mul_re]
  ring

lemma wave_zero {f : ℂ → ℂ} (hf : Continuous f) (hi : Integrable f)
    (h : ∀ s, (∫ y, e (s*y) * f y) = 0) : f = 0 := by
  have hz : 𝓕 f = 0 := by
    funext s
    rw [show s = -2 * conj (conj s / (-2)) by simp [map_ofNat]; ring, ← wave_mathlib, h]
    rfl
  rw [← hf.fourierInv_fourier_eq hi (by rw [hz]; exact integrable_zero ..), hz]
  funext s
  simp [Real.fourierInv_eq_fourier_neg, Real.fourier_eq']

lemma oval {d : ℝ} (hd : 0 < d) (s : ℂ) :
    (∫ y : ℂ, e (s*y) * (G (‖y‖^2 / d) : ℂ)) = d/2 * G (d * ‖s‖^2) := by
  rw [wave_mathlib (fun y => G (‖y‖^2 / d))]
  have hb : 0 < ((↑(2 * π / d) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  have hg : (fun y : ℂ => (G (‖y‖^2 / d) : ℂ)) =
      fun y => Complex.exp (- (↑(2 * π / d) : ℂ) * (‖y‖ : ℂ)^2) := by
    funext y
    rw [G,Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hg, fourier_gaussian_innerProductSpace hb]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  norm_num [norm_mul,G]
  congr 1
  · field_simp
  congr 1
  field_simp

lemma oval_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (fun y : ℂ => G (‖y‖^2 / d)) := by
  by_contra h
  have he := oval hd 0
  simp only [zero_mul,e.map_zero_eq_one,one_mul] at he
  rw [integral_complex_ofReal, integral_undef h, Complex.ofReal_zero] at he
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  exact mul_ne_zero (div_ne_zero hd' two_ne_zero)
    (Complex.ofReal_ne_zero.mpr (G_pos _).ne') he.symm

end Theta.Clarina
end OAI.NumberTheory.RankCircuits.LT
