module

public import OAI.NumberTheory.Langlands.MerBasic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Meromorphic.Complex

/-!
# Standard meromorphic units

Linear exponentials, the coordinate function, Gamma and the Deligne Gamma factors.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical Real

namespace OAI.NumberTheory.Langlands.MerUnits

/-- Exponential of a linear form. -/
def expLinear (a : ℂ) : MerUnits :=
  ofEntire (fun z => Complex.exp (a * z)) (fun _ => by fun_prop)
    ⟨0, Complex.exp_ne_zero _⟩

@[simp] theorem expLinear_apply (a z : ℂ) : expLinear a z = Complex.exp (a * z) := rfl

theorem expLinear_ne_zero (a z : ℂ) : expLinear a z ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem ord_expLinear (a z : ℂ) : (expLinear a).ord z = 0 :=
  (ord_eq_zero_iff _ _).mpr (expLinear_ne_zero _ _)

@[simp] theorem expLinear_zero : expLinear 0 = 1 := by ext; simp

theorem expLinear_add (a b : ℂ) : expLinear (a + b) = expLinear a * expLinear b := by
  ext
  rw [mul_apply_left (expLinear_ne_zero _ _)]
  simp [add_mul, Complex.exp_add]

@[simp] theorem expLinear_neg (a : ℂ) : expLinear (-a) = (expLinear a)⁻¹ := by
  ext; simp [Complex.exp_neg]

/-- The coordinate function `z ↦ z`. -/
def X : MerUnits :=
  ofEntire (fun z => z) (fun _ => analyticAt_id) ⟨1, one_ne_zero⟩

@[simp] theorem X_apply (z : ℂ) : X z = z := rfl

@[simp] theorem ord_X (z : ℂ) : X.ord z = if z = 0 then 1 else 0 := by
  split_ifs with h
  · subst z
    rw [ord_eq_iff]
    change meromorphicOrderAt (fun z : ℂ => z) 0 = _
    simpa using (meromorphicOrderAt_id_sub_const (x := (0 : ℂ)))
  · exact (ord_eq_zero_iff _ _).mpr h

/-- The classical Γ function. -/
@[no_expose] def Gamma : MerUnits :=
  ofMer ⟨Complex.Gamma, fun z => MeromorphicNFOn.Gamma (Set.mem_univ z)⟩ (fun h => by
    have : Complex.Gamma 1 = 0 := congrArg (· 1) h
    simp at this)

@[simp] theorem Gamma_apply (z : ℂ) : Gamma z = Complex.Gamma z := by simp [Gamma]

theorem Gamma_translate_one : Gamma.translate 1 = X * Gamma := by
  apply eq_of_eventuallyEq (z := 0)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [mul_apply_left (show X z ≠ 0 from hz)]
  exact Complex.Gamma_add_one z hz

theorem ord_Gamma_neg_nat (n : ℕ) : Gamma.ord (-n) = -1 := by
  have h (z) : Gamma.ord (z + 1) = (if z = 0 then 1 else 0) + Gamma.ord z := by
    rw [← ord_translate, Gamma_translate_one, ord_mul, ord_X]
  induction n with
  | zero =>
      have h1 : Gamma.ord 1 = 0 := (ord_eq_zero_iff _ _).mpr (by simp)
      simpa using (eq_neg_of_add_eq_zero_right (by simpa [h1] using (h 0).symm) :
        Gamma.ord 0 = -1)
  | succ n ih =>
      have h' := h (-↑(n+1 : ℕ))
      have hz : (-(↑(n+1 : ℕ)) : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)
      rw [ite_eq_right hz, zero_add, show (-(↑(n+1 : ℕ)) : ℂ) + 1 = -n by push_cast; ring, ih] at h'
      exact h'.symm

theorem ord_Gamma (z : ℂ) :
    Gamma.ord z = if ∃ n : ℕ, z = -n then -1 else 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := h
    exact ord_Gamma_neg_nat n
  · exact (ord_eq_zero_iff _ _).mpr (by simpa [Complex.Gamma_eq_zero_iff] using h)

/-- The Γ-factor of a real place. -/
def Gammaℝ : MerUnits :=
  expLinear (-Complex.log π / 2) *
    (precomp (· / 2) (fun _ => by fun_prop) (fun _ => by simp) Gamma)

@[simp] theorem Gammaℝ_apply (z : ℂ) : Gammaℝ z = Complex.Gammaℝ z := by
  rw [Gammaℝ, mul_apply_left (expLinear_ne_zero _ _),
      expLinear_apply, precomp_apply, Gamma_apply, Complex.Gammaℝ_def,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  ring_nf

theorem ord_Gammaℝ (z : ℂ) :
    Gammaℝ.ord z = if ∃ n : ℕ, z = -(2 * n) then -1 else 0 := by
  rw [Gammaℝ, ord_mul, ord_expLinear, ord_precomp, zero_add, ord_Gamma]
  simp [div_eq_iff (two_ne_zero' ℂ), mul_comm]

theorem ord_Gammaℝ_of_re_pos {z : ℂ} (hz : 0 < z.re) : Gammaℝ.ord z = 0 :=
  (ord_eq_zero_iff _ _).mpr (by simpa using Complex.Gammaℝ_ne_zero_of_re_pos hz)

/-- The Γ factor of a complex place, with a factor 2 as in `Complex.Gammaℂ`. -/
def Gammaℂ : MerUnits :=
  const (Units.mk0 2 two_ne_zero) * (expLinear (-Complex.log (2 * π)) * Gamma)

@[simp] theorem Gammaℂ_apply (z : ℂ) : Gammaℂ z = Complex.Gammaℂ z := by
  rw [Gammaℂ, const_mul_apply, mul_apply_left (expLinear_ne_zero _ _),
      expLinear_apply, Gamma_apply, Complex.Gammaℂ_def,
      Complex.cpow_def_of_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), Units.val_mk0]
  ring_nf

theorem ord_Gammaℂ (z : ℂ) :
    Gammaℂ.ord z = if ∃ n : ℕ, z = -n then -1 else 0 := by
  simp [Gammaℂ, ord_Gamma]

theorem Gammaℂ_eq : Gammaℂ = Gammaℝ * Gammaℝ.translate 1 := by
  apply eq_of_eventuallyEq (z := 0)
  refine EventuallyEq.trans ?_ (eventuallyEq_mul _ _ _).symm
  exact Eventually.of_forall fun z => by simp [Complex.Gammaℝ_mul_Gammaℝ_add_one]

theorem ord_Gammaℂ_of_re_pos {z : ℂ} (hz : 0 < z.re) : Gammaℂ.ord z = 0 := by
  rw [Gammaℂ_eq, ord_mul, ord_translate, ord_Gammaℝ_of_re_pos hz,
    ord_Gammaℝ_of_re_pos (by simpa using add_pos hz zero_lt_one), add_zero]

end OAI.NumberTheory.Langlands.MerUnits
