module

public import OAI.NumberTheory.Langlands.RootsBase
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.Linear
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Langlands.Newton

/-!
# Spectra of representations under operations

See `FRep.RootsClass` for `.pi`.
-/

public section

open Polynomial OAI.NumberTheory.Langlands.Polynomial

namespace OAI.NumberTheory.Langlands.LinearMap
open _root_.LinearMap

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (f g : Module.End K M)

theorem charpoly_transpose :
    (Module.Dual.transpose f).charpoly = f.charpoly := by
  let b := Module.finBasis K M
  rw [← charpoly_toMatrix _ b.dualBasis, toMatrix_transpose, Matrix.charpoly_transpose,
    charpoly_toMatrix]

theorem charpoly_mul_comm : (f * g).charpoly = (g * f).charpoly := by
  let b := Module.finBasis K M
  rw [← charpoly_toMatrix _ b, toMatrix_mul, Matrix.charpoly_mul_comm,
    ← toMatrix_mul, charpoly_toMatrix]

end OAI.NumberTheory.Langlands.LinearMap

namespace OAI.NumberTheory.Langlands.FRep

open Extensions

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
  (X Y : FRep k G) (g h : G)

@[simp] theorem charpoly_comp (f : H →* G) (a : H) :
    (X.comp f).charpoly a = X.charpoly (f a) := rfl

theorem charpoly_prod : (X.prod Y).charpoly g = X.charpoly g * Y.charpoly g :=
  LinearMap.charpoly_prodMap (X.ρ g) (Y.ρ g)

theorem charpoly_dual : X.dual.charpoly g = X.charpoly g⁻¹ :=
  LinearMap.charpoly_transpose (X.ρ g⁻¹)

theorem charpoly_mul_comm : X.charpoly (g * h) = X.charpoly (h * g) := by
  rw [charpoly, charpoly, map_mul, map_mul, LinearMap.charpoly_mul_comm]

theorem charpoly_conj : X.charpoly (g * h * g⁻¹) = X.charpoly h := by
  rw [mul_assoc, charpoly_mul_comm, mul_assoc, inv_mul_cancel, mul_one]

theorem charpoly_one_group : X.charpoly 1 = (Polynomial.X - 1) ^ X.dim := by
  rw [charpoly, map_one, LinearMap.charpoly_one]
  rfl

@[simp] theorem charpoly_zero : (0 : FRep k G).charpoly g = 1 := by
  change (0 : FRep k G).charpoly 1 = 1
  rw [charpoly_one_group, dim_zero, pow_zero]

@[simp] theorem charpoly_one : (1 : FRep k G).charpoly g = Polynomial.X - 1 := by
  change (1 : FRep k G).charpoly 1 = _
  rw [charpoly_one_group, dim_one, pow_one]

theorem charpoly_eq_of_dim_eq_one (h : X.dim = 1) :
    X.charpoly g = Polynomial.X - C (X.det g) := by
  rw [det_eq_sign_coeff_charpoly, h, pow_one, neg_one_mul, map_neg, sub_neg_eq_add]
  have hd := (X.natDegree_charpoly g).trans h
  have hd' : (X.charpoly g).degree = 1 := by
    rw [degree_eq_natDegree (X.charpoly_monic g).ne_zero, hd]; rfl
  simpa [(X.charpoly_monic g).leadingCoeff] using eq_X_add_C_of_degree_eq_one hd'

theorem charpoly_line (χ : G →* k) : (line χ).charpoly g = Polynomial.X - C (χ g) := by
  rw [charpoly_eq_of_dim_eq_one _ _ (dim_line χ), det_line]

@[simp] theorem euler_comp (f : H →* G) (a : H) : (X.comp f).euler a = X.euler (f a) := rfl

theorem euler_prod : (X.prod Y).euler g = X.euler g * Y.euler g := by
  unfold euler
  rw [charpoly_prod, reverse_mul_of_domain]

theorem euler_dual : X.dual.euler g = X.euler g⁻¹ :=
  congrArg reverse (X.charpoly_dual g)

@[simp] theorem euler_zero : (0 : FRep k G).euler g = 1 := by
  rw [euler, charpoly_zero, reverse_one]

@[simp] theorem roots_comp (f : H →* G) (a : H) : (X.comp f).roots a = X.roots (f a) := rfl

theorem roots_prod : (X.prod Y).roots g = X.roots g + Y.roots g := by
  unfold roots
  rw [charpoly_prod,
    roots_mul (mul_ne_zero (X.charpoly_monic g).ne_zero (Y.charpoly_monic g).ne_zero)]

theorem roots_dual_eq : X.dual.roots g = X.roots g⁻¹ :=
  congrArg Polynomial.roots (X.charpoly_dual g)

theorem roots_mul_comm : X.roots (g * h) = X.roots (h * g) :=
  congrArg Polynomial.roots (X.charpoly_mul_comm g h)

theorem roots_conj : X.roots (g * h * g⁻¹) = X.roots h :=
  congrArg Polynomial.roots (X.charpoly_conj g h)

theorem roots_one_group : X.roots 1 = Multiset.replicate X.dim 1 := by
  rw [roots, charpoly_one_group, ← C_1, Polynomial.roots_pow, roots_X_sub_C,
    Multiset.nsmul_singleton]

@[simp] theorem roots_zero : (0 : FRep k G).roots g = 0 := by simp [roots]

@[simp] theorem roots_one : (1 : FRep k G).roots g = {1} := by
  rw [roots, charpoly_one, ← C_1, roots_X_sub_C]

@[simp] theorem roots_line (χ : G →* k) : (line χ).roots g = {χ g} := by
  rw [roots, charpoly_line, roots_X_sub_C]

theorem splits_charpoly_pow (hs : (X.charpoly g).Splits) (n : ℕ) :
    (X.charpoly (g ^ n)).Splits := by
  rw [charpoly, map_pow]
  simpa only [aeval_X_pow] using
    LinearMap.splits_charpoly_aeval (X.ρ g) hs (Polynomial.X ^ n)

theorem roots_tensor_of_splits (hs : (X.charpoly g).Splits) (hs' : (Y.charpoly g).Splits) :
    (X.tensor Y).roots g = (X.roots g).tensor (Y.roots g) :=
  LinearMap.roots_charpoly_tensor (X.ρ g) (Y.ρ g) hs hs'

theorem roots_pow_of_splits (hs : (X.charpoly g).Splits) (n : ℕ) :
    X.roots (g ^ n) = (X.roots g).map (· ^ n) := by
  rw [roots, charpoly, map_pow]
  exact LinearMap.roots_charpoly_pow _ hs n

theorem roots_inv_of_splits (hs : (X.charpoly g).Splits) :
    X.roots g⁻¹ = (X.roots g).map (·⁻¹) :=
  LinearMap.roots_charpoly_of_mul_eq_one _ hs (X.ρ g⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])

theorem roots_dual_of_splits (hs : (X.charpoly g).Splits) :
    X.dual.roots g = (X.roots g).map (·⁻¹) :=
  (X.roots_dual_eq g).trans (X.roots_inv_of_splits g hs)

theorem roots_twist_of_splits (hs : (X.charpoly g).Splits) (χ : G →* k) :
    (X.twist χ).roots g = (X.roots g).map (χ g * ·) :=
  LinearMap.roots_charpoly_smul _ hs (χ g)

theorem powerSum_roots_of_splits (hs : (X.charpoly g).Splits) (n : ℕ) :
    (X.roots g).powerSum n = X.char (g ^ n) := by
  rw [Multiset.powerSum, ← X.roots_pow_of_splits g hs]
  exact X.sum_roots_of_splits _ (X.splits_charpoly_pow g hs n)

section
variable [IsAlgClosed k]

theorem roots_tensor : (X.tensor Y).roots g = (X.roots g).tensor (Y.roots g) :=
  X.roots_tensor_of_splits Y g (X.splits_charpoly g) (Y.splits_charpoly g)

theorem roots_pow (n : ℕ) : X.roots (g ^ n) = (X.roots g).map (· ^ n) :=
  X.roots_pow_of_splits g (X.splits_charpoly g) n

theorem roots_inv : X.roots g⁻¹ = (X.roots g).map (·⁻¹) :=
  X.roots_inv_of_splits g (X.splits_charpoly g)

theorem roots_dual : X.dual.roots g = (X.roots g).map (·⁻¹) :=
  X.roots_dual_of_splits g (X.splits_charpoly g)

theorem roots_twist (χ : G →* k) : (X.twist χ).roots g = (X.roots g).map (χ g * ·) :=
  X.roots_twist_of_splits g (X.splits_charpoly g) χ

theorem powerSum_roots (n : ℕ) : (X.roots g).powerSum n = X.char (g ^ n) :=
  X.powerSum_roots_of_splits g (X.splits_charpoly g) n

theorem roots_zpow (n : ℤ) : X.roots (g ^ n) = (X.roots g).map (· ^ n) := by
  cases n with
  | ofNat n => simpa using X.roots_pow g n
  | negSucc n => simp [zpow_negSucc, roots_inv, roots_pow]

theorem zpowerSum_roots (n : ℤ) : (X.roots g).zpowerSum n = X.char (g ^ n) := by
  rw [Multiset.zpowerSum, ← roots_zpow, sum_roots]

end

variable [CharZero k]

theorem charpoly_eq_of_char_pow_eq (Y : FRep k H) (h : H)
    (he : ∀ n : ℕ, X.char (g ^ n) = Y.char (h ^ n)) : X.charpoly g = Y.charpoly h := by
  let K := AlgebraicClosure k
  let A := X.baseChange K
  let B := Y.baseChange K
  have hroots : A.roots g = B.roots h := by
    apply Multiset.eq_of_all_powerSum_eq
    intro n
    rw [powerSum_roots, powerSum_roots]
    exact (LinearMap.trace_baseChange (X.ρ (g ^ n)) K).trans
      ((congrArg (algebraMap k K) (he n)).trans (LinearMap.trace_baseChange (Y.ρ (h ^ n)) K).symm)
  apply Polynomial.map_injective (algebraMap k K) (algebraMap k K).injective
  rw [charpoly, charpoly, ← LinearMap.charpoly_baseChange, ← LinearMap.charpoly_baseChange]
  change A.charpoly g = B.charpoly h
  rw [A.charpoly_eq, B.charpoly_eq, hroots]

variable {X Y}

theorem charpoly_eq_of_char_eq (h : X.char = Y.char) : X.charpoly = Y.charpoly :=
  funext fun g ↦ X.charpoly_eq_of_char_pow_eq g Y g fun _ ↦ congrFun h _

theorem euler_eq_of_char_eq (h : X.char = Y.char) : X.euler = Y.euler := by
  unfold euler; rw [charpoly_eq_of_char_eq h]

theorem roots_eq_of_char_eq (h : X.char = Y.char) : X.roots = Y.roots := by
  unfold roots; rw [charpoly_eq_of_char_eq h]

theorem det_eq_of_char_eq (h : X.char = Y.char) : X.det = Y.det := by
  ext g
  rw [det_eq_sign_coeff_charpoly, det_eq_sign_coeff_charpoly, ← X.natDegree_charpoly g,
    charpoly_eq_of_char_eq h, natDegree_charpoly]

end OAI.NumberTheory.Langlands.FRep
