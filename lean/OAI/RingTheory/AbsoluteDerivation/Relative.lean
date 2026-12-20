module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Basic
public import OAI.RingTheory.AbsoluteDerivation.Basic

/-!
# Relative derivations and polynomial extensions

An absolute derivation vanishing on the base ring gives a relative
derivation. Over the integers this correspondence is a linear equivalence.
On a polynomial ring we prescribe a derivation on coefficients and values
on the variables, obtaining coefficientwise and partial derivatives.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.AbsoluteDerivation

section

variable {A R S : Type*} [CommSemiring A] [CommRing R] [CommRing S] [Algebra R S]
  [Algebra A R]

/-- A relative derivation as an absolute derivation. -/
def ofDerivation [Module A S] (d : Derivation A R S) : AbsoluteDerivation (algebraMap R S) where
  toFun := d
  map_add' := map_add d
  leibniz' x y := by rw [d.leibniz, Algebra.smul_def, Algebra.smul_def, mul_comm (d x)]

@[simp] theorem ofDerivation_apply [Module A S] (d : Derivation A R S) (x : R) :
    (ofDerivation d) x = d x :=
  rfl

section

/-- An absolute derivation killing a base ring as a relative derivation. -/
def relative [Algebra A S] [IsScalarTower A R S] (D : AbsoluteDerivation (algebraMap R S))
    (h : ∀ x, D (algebraMap A R x) = 0) :
    Derivation A R S where
  toFun := D
  map_add' := map_add D
  map_smul' a x := by
    change D (a • x) = a • D x
    rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, h, zero_mul, add_zero,
      ← IsScalarTower.algebraMap_apply]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' x y := by
    change D (x * y) = x • D y + y • D x
    rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, mul_comm (D x)]

@[simp] theorem relative_apply [Algebra A S] [IsScalarTower A R S]
    (D : AbsoluteDerivation (algebraMap R S)) (h : ∀ x, D (algebraMap A R x) = 0) (y : R) :
    D.relative h y = D y :=
  rfl

/-- An absolute derivation as a `Derivation ℤ`. -/
abbrev asDerivation (D : AbsoluteDerivation (algebraMap R S)) : Derivation ℤ R S :=
  D.relative fun x => by rw [eq_intCast, D.map_intCast_eq_zero]

@[simp] theorem asDerivation_apply (D : AbsoluteDerivation (algebraMap R S)) (y : R) :
    D.asDerivation y = D y :=
  rfl

/-- Linear equivalence between the two notions over the integers. -/
def derivationEquiv : AbsoluteDerivation (algebraMap R S) ≃ₗ[S] Derivation ℤ R S where
  toFun := asDerivation
  invFun := ofDerivation
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

end

/-! ## Absolute derivations on polynomials -/

section

open MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S]

section Lift

variable {f : MvPolynomial σ R →+* S}

theorem ext_mvPolynomial {D E : AbsoluteDerivation f} (hC : ∀ x, D (C x) = E (C x))
    (hX : ∀ i, D (X i) = E (X i)) : D = E := by
  ext p
  induction p using MvPolynomial.induction_on with
  | C => apply hC
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [leibniz, leibniz, hp, hX]

variable (f) (D : AbsoluteDerivation (f.comp C)) (v : σ → S)

/-- Derivation of polynomials along a given ring map. -/
def polynomialLift : AbsoluteDerivation f :=
  ofDual (eval₂Hom D.dual fun i => TrivSqZeroExt.inl (f (X i)) + TrivSqZeroExt.inr (v i)) (by
    intro p
    induction p using MvPolynomial.induction_on with
    | C => simp
    | add p q hp hq => rw [map_add, map_add, TrivSqZeroExt.fst_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, hp]; simp)

@[simp] theorem polynomialLift_C (x : R) : polynomialLift f D v (C x) = D x := by
  simp [polynomialLift]

@[simp] theorem polynomialLift_X (i : σ) : polynomialLift f D v (X i) = v i := by
  simp [polynomialLift]

end Lift

section Coeff

variable (D : AbsoluteDerivation (.id R))

/-- Apply a derivation coefficientwise. -/
def polynomialCoeff (σ : Type*) : AbsoluteDerivation (.id (MvPolynomial σ R)) :=
  polynomialLift _ (postcomp C (.id R) D) 0

@[simp] theorem polynomialCoeff_C (x : R) : D.polynomialCoeff σ (C x) = C (D x) :=
  polynomialLift_C ..

@[simp] theorem polynomialCoeff_X (i : σ) : D.polynomialCoeff σ (X i) = 0 :=
  polynomialLift_X ..

@[simp] theorem coeff_polynomialCoeff (m : σ →₀ ℕ) (p : MvPolynomial σ R) :
    (D.polynomialCoeff σ p).coeff m = D (p.coeff m) := by
  classical
  induction p using MvPolynomial.induction_on generalizing m with
  | C => rw [polynomialCoeff_C, coeff_C, coeff_C]; split <;> simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hp, hq]
  | mul_X p i hp =>
    rw [leibniz, polynomialCoeff_X, mul_zero, zero_add, RingHom.id_apply, coeff_mul_X', coeff_mul_X']
    split
    · exact hp _
    · rw [map_zero]

end Coeff

/-- A polynomial-variable partial derivative (definitionally `MvPolynomial.pderiv`). -/
def polynomialPartial (i : σ) : AbsoluteDerivation (.id (MvPolynomial σ R)) where
  toFun := pderiv i
  map_add' := map_add _
  leibniz' p q := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm q]
    rfl

theorem polynomialPartial_apply (i : σ) (p : MvPolynomial σ R) :
    polynomialPartial i p = pderiv i p :=
  rfl

@[simp] theorem polynomialPartial_C (i : σ) (x : R) : polynomialPartial i (C x) = 0 :=
  pderiv_C

@[simp] theorem polynomialPartial_X [DecidableEq σ] (i j : σ) :
    polynomialPartial i (X j : MvPolynomial σ R) = if i = j then 1 else 0 := by
  rw [polynomialPartial_apply, pderiv_X, Pi.single_apply]; simp only [eq_comm]

variable {ι : Type*} (D : ι → AbsoluteDerivation (.id R))

/-- The coefficient derivatives `D` together with all the polynomial-variable derivatives. -/
def polynomialPartials (σ : Type*) : ι ⊕ σ → AbsoluteDerivation (.id (MvPolynomial σ R)) :=
  Sum.elim (fun i => (D i).polynomialCoeff σ) polynomialPartial

@[simp] theorem polynomialPartials_inl (i : ι) : polynomialPartials D σ (.inl i) = (D i).polynomialCoeff σ := rfl

@[simp] theorem polynomialPartials_inr (j : σ) : polynomialPartials D σ (.inr j) = polynomialPartial j := rfl

end

end OAI.RingTheory.AbsoluteDerivation
