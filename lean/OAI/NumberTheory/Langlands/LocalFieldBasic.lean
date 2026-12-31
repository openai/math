module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Field.ProperSpace

/-!
# Local fields

The `LocalFld` class: local fields of characteristic zero, with
the norm that extends the usual absolute value on ℝ or on ℚ_p.
Keep this norm separate from the module (`modulus`), the
`absDegree`-th power of the norm.

A local extension is normally written
`[Algebra K L] [NormSMulClass K L]`. Continuity of `algebraMap`
already implies `NormSMulClass` because of our normalization; but
the norm compatibility makes for more immediate constructions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

section Algebra

variable {K L : Type} [NormedField K] [NormedField L] [Algebra K L]

theorem normSMulClass_of_norm_algebraMap (h : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) :
    NormSMulClass K L where
  norm_smul x y := by rw [Algebra.smul_def, norm_mul, h]

variable [NormSMulClass K L]

@[simp low]
theorem norm_algebraMap'' (x : K) : ‖algebraMap K L x‖ = ‖x‖ := by
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]

variable (K L)

/-- Turn norm compatibility into a `NormedAlgebra` instance, when needed. -/
abbrev toNormedAlgebra : NormedAlgebra K L where
  norm_smul_le x y := (norm_smul x y).le

theorem isometry_algebraMap : Isometry (algebraMap K L) :=
  AddMonoidHomClass.isometry_of_norm (algebraMap K L) norm_algebraMap''

end Algebra

/-- The norm extends the real absolute value. -/
class IsArch (K : Type) [NormedField K] : Prop where
  norm_nat (n : ℕ) : ‖(n : K)‖ = n

/-- A local field in characteristic zero, with standard norm normalization.
Use with `[IsUltrametricDist K]` in the nonarchimedean case and
`[IsArch K]` in the archimedean case. -/
class LocalFld (K : Type) [NontriviallyNormedField K] : Prop
    extends LocallyCompactSpace K, CharZero K where
  normalized : IsArch K ∨
    IsUltrametricDist K ∧ ∃ p : Nat.Primes, ‖(p.val : K)‖ = (p.val : ℝ)⁻¹

variable (K : Type) [NontriviallyNormedField K]

namespace LocalFld

theorem dichotomy [LocalFld K] : IsArch K ∨ IsUltrametricDist K :=
  (normalized (K := K)).imp_right And.left

instance (priority := low) [LocalFld K] : ProperSpace K :=
  .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K

/-- An extension of local fields is finite-dimensional. -/
theorem finiteDimensional (L : Type) [NontriviallyNormedField L] [LocalFld K] [LocalFld L]
    [Algebra K L] [NormSMulClass K L] :
    FiniteDimensional K L :=
  .of_locallyCompactSpace K

end LocalFld

/-- Closure of the prime field (the base ℝ or ℚ_p). -/
def primeBase : Subfield K := (⊥ : Subfield K).topologicalClosure

/-- Absolute degree (over the closure of the prime field). -/
def absDegree : ℕ := Module.finrank (primeBase K) K

private theorem primeBase_nontrivial [LocalFld K] :
    ∃ x : primeBase K, 1 < ‖x‖ := by
  rcases LocalFld.normalized (K := K) with h | ⟨-, p, hp⟩
  · refine ⟨2, ?_⟩
    change 1 < ‖((2 : primeBase K) : K)‖
    simpa using (h.norm_nat 2).symm ▸ (by norm_num : (1 : ℝ) < ((2 : ℕ) : ℝ))
  · refine ⟨(p.val : primeBase K)⁻¹, ?_⟩
    change 1 < ‖(((p.val : primeBase K)⁻¹ : primeBase K) : K)‖
    have hp' : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
    simpa [hp] using hp'

theorem absDegree_pos [LocalFld K] : 0 < absDegree K := by
  let : NontriviallyNormedField (primeBase K) := { non_trivial := primeBase_nontrivial K }
  have : CompleteSpace (primeBase K) :=
    Subfield.isClosed_topologicalClosure (⊥ : Subfield K) |>.completeSpace_coe
  have : FiniteDimensional (primeBase K) K := .of_locallyCompactSpace _
  exact Module.finrank_pos

open scoped NNReal

variable [LocalFld K]

/-- The Haar modulus: `‖x‖₊ ^ absDegree K`. -/
def modulus : K →*₀ ℝ≥0 where
  toFun x := ‖x‖₊ ^ absDegree K
  map_zero' := by rw [nnnorm_zero, zero_pow (absDegree_pos K).ne']
  map_one' := by rw [nnnorm_one, one_pow]
  map_mul' x y := by rw [nnnorm_mul, mul_pow]

variable {K}

theorem modulus_apply (x : K) : modulus K x = ‖x‖₊ ^ absDegree K := rfl

theorem coe_modulus (x : K) : (modulus K x : ℝ) = ‖x‖ ^ absDegree K := by
  rw [modulus_apply, NNReal.coe_pow, coe_nnnorm]

variable (K)

@[fun_prop]
theorem continuous_modulus : Continuous (modulus K) :=
  continuous_nnnorm.pow _

end OAI.NumberTheory.Langlands
