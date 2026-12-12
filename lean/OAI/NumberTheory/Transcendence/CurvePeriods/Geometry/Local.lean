module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Subspace property and local test systems

Definitions for the Diophantine side of paper 6.

* `IntegerProduct`: formulation of a subspace property on integer vectors.
* `Tests`: weighted finite family of local rows.
* `Tests.Pulls`: filtered maps.
* `Tests.cost`: maximum total weight of a test basis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods


/-- A subspace property on integer vectors. At each of ∞ and the finitely
many primes in S, take an independent system (a square matrix with linearly
independent rows). Then all nonzero integer vectors with small product of
values lie in a finite union of proper rational linear subspaces. To allow
coefficient fields of different types this definition is parametric in the
local normed fields A (at ∞), P p (at p) and subfields of allowable
coefficients E and D p respectively. -/
def IntegerProduct (S : Finset Nat.Primes) {A : Type} [NormedField A] [CharZero A]
    (E : IntermediateField ℚ A)
    {P : S → Type} [∀ p, NormedField (P p)] [∀ p, CharZero (P p)]
    (D : ∀ p, IntermediateField ℚ (P p)) : Prop :=
  ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
  ∀ (a : Matrix d d A) (b : ∀ p, Matrix d d (P p)),
  LinearIndependent A a.row → (∀ p, LinearIndependent (P p) (b p).row) →
  (∀ i j, a i j ∈ E) → (∀ p i j, b p i j ∈ D p) →
  ∀ ε : ℝ, 0 < ε →
    ∃ W : Finset (Submodule ℚ (d → ℚ)), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ x : d → ℤ, x ≠ 0 →
      (∏ i, ‖a.mulVec (fun j => x j) i‖) *
        (∏ p : S, ∏ i, ‖(b p).mulVec (fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
      ∃ w ∈ W, (fun j => (x j : ℚ)) ∈ w

/-- A finite family of weighted rows over an extension L of K, evaluated
on the K-space V. A row means a K-linear map V → L; equivalently a
linear form on V after scalar extension to L. -/
structure Tests (K L V : Type) [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] where
  ι : Type
  [finite : Finite ι]
  row : ι → V →ₗ[K] L
  wt : ι → ℝ

attribute [instance] Tests.finite

namespace Tests

open Module

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The rows span the space of L-valued linear forms. -/
def Spans (A : Tests K L V) : Prop :=
  Submodule.span L (Set.range A.row) = ⊤

/-- This agrees with asking that all coefficients of all rows (in any
K-basis of V) belong to E. -/
def DefinedOver (A : Tests K L V) (E : IntermediateField K L) : Prop :=
  ∀ j x, A.row j x ∈ E

@[implicit_reducible]
def comp (B : Tests K L W) (f : V →ₗ[K] W) : Tests K L V where
  ι := B.ι
  row j := (B.row j).comp f
  wt := B.wt

@[implicit_reducible]
def restrict (A : Tests K L V) (U : Submodule K V) : Tests K L U :=
  A.comp U.subtype

@[implicit_reducible]
def sub (A : Tests K L V) {J : Type} [Finite J] (f : J → A.ι) : Tests K L V where
  ι := J
  row j := A.row (f j)
  wt j := A.wt (f j)

@[implicit_reducible]
def append (A B : Tests K L V) : Tests K L V where
  ι := A.ι ⊕ B.ι
  row := Sum.elim A.row B.row
  wt := Sum.elim A.wt B.wt

def flag (A : Tests K L V) (s : ℝ) : Submodule L (V →ₗ[K] L) :=
  Submodule.span L {φ | ∃ i, s ≤ A.wt i ∧ A.row i = φ}

/-- A filtered map: every row of B pulls back to a linear combination of
rows of A of at least the same weight. -/
def Pulls (A : Tests K L V) (B : Tests K L W) (f : V →ₗ[K] W) : Prop :=
  ∀ j, (B.row j).comp f ∈ A.flag (B.wt j)

/-- That rows selected from the list form a basis. -/
def IsBasis (A : Tests K L V) {J : Type} [Finite J] (r : J → A.ι) : Prop :=
  (A.sub r).Spans ∧ LinearIndependent L (A.row ∘ r)

/-- Local determinant weight: maximum total weight of a basis. -/
def cost (A : Tests K L V) : ℝ :=
  sSup {b | ∃ r : Fin (finrank K V) → A.ι, A.IsBasis r ∧ ∑ i, A.wt (r i) = b}

/-- Local maximum at time t. We scale via exp rather than exp₂;
correspondingly our height costs will also use natural logs.
Including 0 ensures the correct result in case there are no rows. -/
def mag [Norm L] (A : Tests K L V) (t : ℝ) (x : V) : ℝ :=
  sSup (insert 0 (Set.range fun j => Real.exp (A.wt j * t) * ‖A.row j x‖))

/-! ## Matrix input -/

variable {J d : Type} [Finite J]

/-- A family on coordinate space given by a matrix and a list of weights
on its rows. -/
@[implicit_reducible]
def ofMatrix (K : Type) [Field K] [Algebra K L] [Finite d]
    (M : Matrix J d L) (a : J → ℝ) : Tests K L (d → K) where
  ι := J
  row j := (Pi.basisFun K d).constr L (M j)
  wt := a

/-- The matrix of coefficients. -/
def matrix [Finite d] (A : Tests K L (d → K)) : Matrix A.ι d L :=
  Matrix.of fun j => ((Pi.basisFun K d).constr L).symm (A.row j)

lemma ofMatrix_apply [Fintype d] (M : Matrix J d L) (a : J → ℝ) (j : J)
    (x : d → K) :
    (ofMatrix K M a).row j x = M.mulVec (fun i => algebraMap K L (x i)) j := by
  change ((Pi.basisFun K d).constr L (M j)) x = ∑ i, _
  simp [Basis.constr_apply_fintype, Algebra.smul_def, mul_comm]

lemma matrix_mulVec [Fintype d] (A : Tests K L (d → K)) (j : A.ι)
    (x : d → K) :
    A.matrix.mulVec (fun i => algebraMap K L (x i)) j = A.row j x := by
  rw [← ofMatrix_apply A.matrix A.wt j x]
  exact DFunLike.congr_fun (((Pi.basisFun K d).constr L).apply_symm_apply (A.row j)) x

variable (K)

lemma ofMatrix_li_iff [Finite d] (M : Matrix J d L) (a : J → ℝ) :
    LinearIndependent L (ofMatrix K M a).row ↔ LinearIndependent L M.row := by
  let e := (Pi.basisFun K d).constr (M' := L) L
  exact ⟨LinearIndependent.of_comp e.toLinearMap, fun h => h.map' e.toLinearMap e.ker⟩

lemma ofMatrix_spans [Finite d] {M : Matrix d d L}
    (h : LinearIndependent L M.row) (a : d → ℝ) :
    (ofMatrix K M a).Spans := by
  let := Fintype.ofFinite d
  let e := (Pi.basisFun K d).constr (M' := L) L
  change Submodule.span L (Set.range (e.toLinearMap ∘ M.row)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, h.span_eq_top_of_card_eq_finrank'
    (finrank_fintype_fun_eq_card L).symm, Submodule.map_top]
  exact e.range

/-- The standard coordinate rows (weight zero). -/
@[implicit_reducible]
def coords (L d : Type) [Field L] [Algebra K L] [Finite d] :
    Tests K L (d → K) where
  ι := d
  row i := (Algebra.linearMap K L).comp (LinearMap.proj i)
  wt _ := 0

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
