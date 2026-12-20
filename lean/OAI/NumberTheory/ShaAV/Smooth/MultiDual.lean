module

public import OAI.NumberTheory.ShaAV.Smooth.DPol
public import OAI.NumberTheory.ShaAV.Smooth.PDeriv
public import OAI.NumberTheory.ShaAV.Inf.Arc
public import Mathlib.Algebra.TrivSqZeroExt.Basic

set_option backward.isDefEq.respectTransparency false

/-!
# Multi-dual numbers

For a set `σ`, use the square-zero algebra on `σ` infinitesimal directions. First-order
truncation of series defines an algebra map into this ring.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV

open TrivSqZeroExt

/-- Multi-dual numbers. -/
abbrev MultiDual (σ : Type*) := TrivSqZeroExt ℂ (σ → ℂ)

namespace MultiDual
variable {σ ι : Type*}

instance : Aug (MultiDual σ) where
  res := fstHom ℂ ℂ (σ → ℂ)
  unit h := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)

lemma res_eq (x : MultiDual σ) : Aug.res x = x.fst := rfl

lemma snd_mul_apply (x y : MultiDual σ) (j : σ) :
    (x * y).snd j = x.fst * y.snd j + y.fst * x.snd j := by
  rw [snd_mul, op_smul_eq_smul]
  simp

section
open MvPolynomial

lemma fst_aeval (f : MvPolynomial ι ℂ) (z : ι → MultiDual σ) :
    (aeval z f).fst = eval (fun i => (z i).fst) f := by
  rw [← res_eq, comp_aeval_apply]
  simp [res_eq]

lemma snd_aeval [Fintype ι] (f : MvPolynomial ι ℂ) (z : ι → MultiDual σ) (j : σ) :
    (aeval z f).snd j = dPol f (fun i => (z i).fst) (fun i => (z i).snd j) := by
  induction f using MvPolynomial.induction_on with
  | C => simp [algebraMap_eq_inl, dPol_C]
  | add f g hf hg => rw [map_add, snd_add, Pi.add_apply, hf, hg, dPol_add]
  | mul_X f i hf =>
    rw [map_mul, snd_mul_apply, hf, fst_aeval, aeval_X, dPol_mul, dPol_X, eval_X]

end

section
open MvPowerSeries

lemma coeff_linear_mul (f g : MvPowerSeries σ ℂ) (j : σ) :
    coeff (Finsupp.single j 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single j 1) g +
      constantCoeff g * coeff (Finsupp.single j 1) f := by
  simp only [← constantCoeff_eulerPDeriv, Derivation.leibniz, smul_eq_mul, map_add, map_mul]

/-- First jet algebra homomorphism. -/
def trunc : MvPowerSeries σ ℂ →ₐ[ℂ] MultiDual σ where
  toFun f := (constantCoeff f, fun j => coeff (Finsupp.single j 1) f)
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp
  map_one' := by
    classical
    ext <;> simp [coeff_one]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · simp
    · funext j
      rw [snd_mul_apply]
      exact coeff_linear_mul f g j
  commutes' c := by
    classical
    ext <;> simp [algebraMap_eq_inl, algebraMap_apply, coeff_C]

end
end MultiDual
end SAV
