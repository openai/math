module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.ApproximationSequence
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.ProductInequality

/-!
# From a Key rule to adelic approximation: interface

Take a whole class of varying comparisons (`PackPred`).
* `PackAlgebra` records the operations needed on the class.
* `KeyRule` says the sequence obstruction `KeySeq` cannot occur for
  weight systems compatible with such comparisons.
* `KeyImplication` : given both properties, we have adelic approximation
  and linear relation descent.

`KeySeq` is a single-sample version of a Key obstruction.
It has *eventual separation* for each fixed rational high-chart test
(see `KeyBase`). The compatibility conditions are stated directly
on the weight system, without reference to particular constructions
of the class or deformations. At infinity the forms must be rational
in Betti coordinates (at endpoint). At finite places the forms deform
by power series; near complex 0 they admit changes of basis preserving
the weight filtration, making them rational in Betti coordinates.

The Key rule is to be proven for an actual geometric class,
separately from the abstraction here.

As in `KeyBase`, comparisons `P` are on the **test space**, so the matrix
taking point coordinates de Rham → Betti is `Pᵀ` (and a system of rational
Betti rows defines the tests by multiplying that matrix on the left).
-/

@[expose] public section
noncomputable section
open NumberField Matrix Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

open CurvePeriods Arith

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Finite dependence of the endpoint Betti ℚ-lattice on the conjugation. -/
def EndpointFinite (P : Pack n) : Prop :=
  ∃ F : IntermediateField ℚ qbar, FiniteDimensional ℚ F ∧
    ∀ σ τ : qbar →+* ℂ, Set.EqOn σ τ (F : Set qbar) →
      ∃ A : Matrix n n ℚ, (P σ 1).val = (P τ 1).val * A.map (algebraMap ℚ ℂ)

/-- Operations needed on the chosen class. Only a simple form of quotient,
with the same rational map intertwining both coordinates, is needed. -/
structure PackAlgebra (V : PackPred) : Prop where
  unit : V (fun _ _ => (1 : GL Unit ℂ))
  kronecker ⦃n m : Type⦄ [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : Pack n} {Q : Pack m} : V P → V Q → V (Pack.kronecker P Q)
  sum ⦃n m : Type⦄ [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : Pack n} {Q : Pack m} : V P → V Q → V (Pack.sum P Q)
  quotient ⦃n m : Type⦄ [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : Pack n} {Q : Pack m} (R : Matrix m n ℚ) :
    V P → Function.Surjective R.mulVec →
    (∀ σ z, R.map (algebraMap ℚ ℂ) * (P σ z).val =
      (Q σ z).val * R.map (algebraMap ℚ ℂ)) → V Q
  twist ⦃n : Type⦄ [DecidableEq n] [Fintype n] {P : Pack n}
    (τ : qbar →+* qbar) : V P → V (Pack.twist P τ)
  finite ⦃n : Type⦄ [DecidableEq n] [Fintype n] {P : Pack n} : V P → EndpointFinite P

variable {K : Type} [Field K] [NumberField K]

def svalK {F : Type*} [NormedField F] (σ : K →+* F) (z : F) (a : PowerSeries K) : F :=
  ∑' k : ℕ, σ (PowerSeries.coeff k a) * z ^ k

/-- Variant of `Strict` over the working number field. -/
structure KStrict (v : Place K) (a : PowerSeries K) : Prop where
  arch (σ : K →+* ℂ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ k, ‖σ (PowerSeries.coeff k a)‖ ≤ C ^ (k+1)
  denom : ∃ C : ℕ, ∀ k, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ (k+1) ∧
    ∀ j ≤ k, IsIntegral ℤ ((D : K) * PowerSeries.coeff j a)
  decay : ∃ C r : ℝ, 1 < r ∧ ∀ k, v.abv (PowerSeries.coeff k a) * r ^ k ≤ C

variable [Algebra K qbar]

def BlockAligned (A S : Matrix n n ℂ) (f : n → ℝ) : Prop :=
  ∃ (R : Matrix n n ℚ) (H : Matrix n n ℂ),
    IsUnit R ∧ IsUnit H ∧ (∀ i j, f j < f i → H i j = 0) ∧ R.map (algebraMap ℚ ℂ) * A = H * S

def FinAligned (P : Pack n) (v : Place K) (M : Matrix n n v.Completion) (f : n → ℝ) : Prop :=
  ∃ (S : Matrix n n (PowerSeries K)) (c : v.Completion), (∀ i j, KStrict v (S i j)) ∧
    c ≠ 0 ∧ S.map (svalK (algebraMap K _) 1) = c • M ∧
    ∀ σ, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      BlockAligned (P σ z).valᵀ (S.map (svalK (σ.comp (algebraMap K _)) z)) f

structure Aligned {S : Marks K} (P : Pack n) (i : RootI K) (B : BasisSystem S n) : Prop where
  arch (v : InfinitePlace K) (σ : qbar →+* ℂ) :
    σ.comp (algebraMap K qbar) = i.embedding v →
    ∃ R : Matrix n n ℚ, testArch B i v = R.map (algebraMap ℚ ℂ) * (P σ 1).valᵀ
  fin (v : S.finite) : FinAligned P (S.fin v).val (B.matrix (S.fin v)) (B.wt (S.fin v))

def topChart (P : Pack n) : Matrix n n ℂ := (P (algebraMap qbar ℂ) 1).valᵀ

def KeyRule (V : PackPred) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [NumberField K] [Algebra K qbar] ⦃S : Marks K⦄
    ⦃n : Type⦄ [DecidableEq n] [Fintype n]
    ⦃P : Pack n⦄ ⦃i : RootI K⦄ ⦃B : BasisSystem S n⦄,
    V P → Oriented i → Aligned P i B → KeySeq B (topChart P) → False

def HorizontalProduct (V : PackPred) : Prop :=
  ∀ H : Fields, AdmissibleFields H → H none ≤ archAt V →
    (∀ p : Nat.Primes, H (some p) ≤ fieldAt V p.val) →
    AdelicProperty H

def KeyImplication : Prop :=
  ∀ V : PackPred, PackAlgebra V → KeyRule V → HorizontalProduct V ∧ LinearLocus V

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic
