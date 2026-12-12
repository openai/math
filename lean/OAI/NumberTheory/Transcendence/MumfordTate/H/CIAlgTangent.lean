module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgEqns
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Infinitesimal projective equivalences
-/

public section
noncomputable section

open MvPolynomial
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

section

variable {J K R : Type*} [Fintype K] [CommRing R]

/-- Tuple of linear polynomials defined by a matrix. -/
@[expose] def mulX (B : Matrix J K R) : J → MvPolynomial K R :=
  (B.map C) *ᵥ X

theorem mulX_apply (B : Matrix J K R) (j : J) :
    mulX B j = ∑ k, C (B j k) * X k := rfl

theorem homog_mulX (B : Matrix J K R) (j : J) :
    (mulX B j).IsHomogeneous 1 := by
  rw [mulX_apply]
  exact IsHomogeneous.sum _ _ _ fun _ _ =>
    (isHomogeneous_C ..).mul (isHomogeneous_X ..)

theorem mulX_add (A B : Matrix J K R) :
    mulX (A+B) = mulX A + mulX B := by
  simp [mulX, Matrix.map_add, Matrix.add_mulVec]

theorem mulX_smul (a : R) (B : Matrix J K R) :
    mulX (a • B) = a • mulX B := by
  ext1
  simp [mulX_apply, smul_eq_C_mul, Finset.mul_sum, mul_assoc]

@[simp] theorem map_mulX {S : Type*} [CommRing S] (a : R →+* S) (B : Matrix J K R) (j : J) :
    map a (mulX B j) = mulX (B.map a) j := by
  simp [mulX_apply]

@[simp] theorem mulX_one [DecidableEq K] :
    mulX (1 : Matrix K K R) = X := by
  rw [mulX, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

end

namespace Eqns

variable {P : Format} {R : Type} [CommRing R] (f : Eqns P R)

/-- Infinitesimal action on equations by variable change. -/
def jacAct : Matrix P.J P.J R →ₗ[R] Eqns P R where
  toFun B := ⟨fun i => ∑ j, pderiv j (f i) * mulX B j, by
    intro i
    apply IsHomogeneous.sum _ _ _
    intro j _
    simpa only [Nat.sub_add_cancel (P.pos i)] using
      ((f.homog i).pderiv (i := j)).mul (homog_mulX B j)⟩
  map_add' := by
    intro A B
    apply ext
    simp only [mulX_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_apply,
      implies_true]
  map_smul' := by
    intro a B
    apply ext
    simp only [mulX_smul, Pi.smul_apply, mul_smul_comm, smul_apply, RingHom.id_apply,
      Finset.smul_sum, implies_true]

theorem jacAct_apply (B : Matrix P.J P.J R) (i : P.I) :
    f.jacAct B i = ∑ j, pderiv j (f i) * mulX B j := by rfl

/-- Tangent to the orbit (infinitesimal action, plus ideal multiples). -/
@[expose] def Tangent (δ : Eqns P R) : Prop :=
  ∃ B, ∀ i, δ i - f.jacAct B i ∈ f.ideal

/-- Lie stabilizer test. -/
@[expose] def LieScalar : Prop :=
  ∀ B, (∀ i, f.jacAct B i ∈ f.ideal) → ∃ a : R, B = a • (1 : Matrix P.J P.J R)

def W : Submodule R (Eqns P R) where
  carrier := {δ | f.Tangent δ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro δ ε ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨A+B,fun i => ?_⟩
    rw [add_apply, map_add, add_apply, add_sub_add_comm]
    exact Ideal.add_mem _ (hA i) (hB i)
  smul_mem' := by
    rintro a δ ⟨A,hA⟩
    refine ⟨a • A,fun i => ?_⟩
    rw [smul_apply, map_smul, smul_apply, ← smul_sub, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (hA i)

theorem mem_W {δ} : δ ∈ f.W ↔ f.Tangent δ := Iff.rfl

end Eqns

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
