module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.Analysis.Nash.AlgebraicGerms
public import OAI.Analysis.MatrixConnection
public import OAI.NumberTheory.Transcendence.Groups.Lie.Defs
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolynomialConnection
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Field differentials for mixed Hodge comparison

An analytic comparison germ interpolates conjugate comparisons for
automorphisms fixing the algebraic numbers. Period differentials from
such germs detect the Mumford–Tate Lie algebra and bound the
transcendence degree of the field of coordinates and periods.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials

open Groups Matrix Filter OAI.Analysis.Nash OAI.Analysis.MatrixConnection
open scoped Matrix.Norms.Elementwise
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## ComparisonGenerators objects -/

/-- A mixed Hodge comparison object X in coordinates.
`X.P` is comparison, Betti to de Rham, column convention.
X also encodes the Hodge structure (see the realized-system Hodge action). -/
abbrev HodgeSystem := RSys ⊤ HT

/-- Abstract input: a relation between X and comparison for its σ-conjugate. -/
abbrev ComparisonGenerators : Type 1 :=
  GalC → ∀ {n : Type} [DecidableEq n] [Fintype n], HodgeSystem n → GL n ℂ → Prop

/-- GeneratedCohomology, and comparison for its σ-conjugate.

* On input generators.
* On sums, duals etc., same operations at σ.
* Can also change frames (b, d take old to new coordinates):
  * b on Betti (rational),
  * d on de Rham,
  * b' on Betti of the conjugate (rational).
-/
inductive ConjugateComparison (G : ComparisonGenerators) (σ : GalC) :
    ∀ {n : Type} [DecidableEq n] [Fintype n], HodgeSystem n → GL n ℂ → Prop
  | input {n : Type} [DecidableEq n] [Fintype n] {X : HodgeSystem n} {P : GL n ℂ} :
      G σ X P → ConjugateComparison G σ X P
  | zero {n : Type} [DecidableEq n] [Fintype n] [IsEmpty n] (X : HodgeSystem n) : ConjugateComparison G σ X 1
  | unit : ConjugateComparison G σ (RSys.unit ..) 1
  | sum {n : Type} [DecidableEq n] [Fintype n]
      {m : Type} [DecidableEq m] [Fintype m] {X : HodgeSystem n} {Y : HodgeSystem m} {P : GL n ℂ} {Q : GL m ℂ} :
      ConjugateComparison G σ X P → ConjugateComparison G σ Y Q → ConjugateComparison G σ (X.sum Y) (glSum (P, Q))
  | dual {n : Type} [DecidableEq n] [Fintype n] {X : HodgeSystem n} {P : GL n ℂ} :
      ConjugateComparison G σ X P → ConjugateComparison G σ X.dual (glDual P)
  | tensor {n : Type} [DecidableEq n] [Fintype n]
      {m : Type} [DecidableEq m] [Fintype m] {X : HodgeSystem n} {Y : HodgeSystem m} {P : GL n ℂ} {Q : GL m ℂ} :
      ConjugateComparison G σ X P → ConjugateComparison G σ Y Q → ConjugateComparison G σ (X.tens Y) (glTens (P, Q))
  | reframe {n : Type} [DecidableEq n] [Fintype n] {X : HodgeSystem n} {P : GL n ℂ}
      (b d b' : GL n ℂ) :
      ConjugateComparison G σ X P → IsRationalPoint ℚ b → IsRationalPoint ℚ b' →
      ConjugateComparison G σ (X.changeFrames b d) (twist σ d * P * b'⁻¹)
  | reindex {n : Type} [DecidableEq n] [Fintype n]
      {m : Type} [DecidableEq m] [Fintype m] {X : HodgeSystem n} {P : GL n ℂ} (e : n ≃ m) :
      ConjugateComparison G σ X P → ConjugateComparison G σ (X.reindex e) (glReindex e P)

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Actual cohomology (allowing sums, duals etc.).
Conjugation by the identity. -/
def GeneratedCohomology (G : ComparisonGenerators) (X : HodgeSystem n) : Prop := ConjugateComparison G 1 X X.P

variable {ι : Type} [Fintype ι]

/-- A germ of comparison at y:

* analytic (ambient),
* equals comparison,
* interpolates comparisons for σ fixing algebraic numbers,
  close to identity in pointwise topology (we only ask to sample the
  germ there).
-/
structure ComparisonGerm (G : ComparisonGenerators) (X : HodgeSystem n) (y : ι → ℂ) (c : (ι → ℂ) → Matrix n n ℂ) : Prop where
  analytic : AnalyticAt ℂ c y
  value : c y = X.P.val
  interpolates : ∀ᶠ σ : GalC in galNear ⊤, Fixes σ qbar →
    ∃ P, ConjugateComparison G σ X P ∧ c (σ ∘ y) = P.val

/-! ## Gauss–Manin reading -/

section
variable {K R : Type} [Field K] [Algebra K ℂ] [CommRing R] [Algebra K R]

/-- Analytic horizontality with connection matrix A at x, tested along arcs.
Thus a smooth base over the algebraics, x any point,
a the affine coordinates (we don't even need generation).
-/
def HasHorizontalGerm (A : Matrix n n Ω[R⁄K]) (a : ι → R) (x : R →ₐ[K] ℂ)
    (c : (ι → ℂ) → Matrix n n ℂ) : Prop :=
  ∀ γ : AnalyticDisk K R, γ.point 0 = x →
    HasDerivAt (fun z => c (γ.point z ∘ a)) (- (A.map γ.contractDifferential * c (x ∘ a))) 0

/-- Evaluate A on the tangent vector of δ. -/
def connectionOnDerivation (alg : ∀ k, algebraMap K ℂ k ∈ qbar)
    (A : Matrix n n Ω[R⁄K]) (x : R →ₐ[K] ℂ) (δ : Derivation ℚ ℂ ℂ) :=
  A.map (contractTangent x (fieldDerivationTangent alg x δ))

/-- ∇δ P(x). -/
def covariantDerivative (alg : ∀ k, algebraMap K ℂ k ∈ qbar)
    (A : Matrix n n Ω[R⁄K]) (x : R →ₐ[K] ℂ)
    (P : Matrix n n ℂ) (δ : Derivation ℚ ℂ ℂ) :=
  P.map δ + connectionOnDerivation alg A x δ * P

end

/-! ## Main statement -/

def mumfordTateGroup (X : HodgeSystem n) := X.mt id

def mumfordTateDimension (X : HodgeSystem n) := zdim (SetLike.coe (mumfordTateGroup X))

def periodField (X : HodgeSystem n) (y : ι → ℂ) :=
  IntermediateField.adjoin ℚ (Set.range y ∪ Set.range (Function.uncurry X.P.val))

/-- For any comparison germ as above. Here `discrepancy y c δ`
is c(y)⁻¹ (δ(c(y)) − dc(δ y)). -/
structure DifferentialConclusions (X : HodgeSystem n) (y : ι → ℂ)
    (c : (ι → ℂ) → Matrix n n ℂ) : Prop where
  lie : Set.range (discrepancy y c) = SetLike.coe (lieOf (mumfordTateGroup X))
  transcendence : (mumfordTateDimension X : Cardinal) ≤ Algebra.trdeg ℚ (periodField X y)
  gaussManin {K R : Type} [Field K] [Algebra K ℂ] [CommRing R] [Algebra K R] [Algebra.Smooth K R]
    (alg : ∀ k, algebraMap K ℂ k ∈ qbar)
    (A : Matrix n n Ω[R⁄K]) (a : ι → R) (x : R →ₐ[K] ℂ) (h : y = x ∘ a)
    (flat : HasHorizontalGerm A a x c) :
    (∀ δ, discrepancy y c δ = (c y)⁻¹ * covariantDerivative alg A x (c y) δ) ∧
    (∀ δ, covariantDerivative alg A x (c y) δ = c y * discrepancy y c δ) ∧
    Set.range (fun δ => (c y)⁻¹ * covariantDerivative alg A x (c y) δ) =
      SetLike.coe (lieOf (mumfordTateGroup X))

/-- Field differentials of periods. Intrinsic even under
all Hodge maps, in particular independent of frames as operator. -/
structure ComparisonTheorem (G : ComparisonGenerators) : Prop where
  empty {n : Type} [DecidableEq n] [Fintype n] [IsEmpty n] (X : HodgeSystem n) : GeneratedCohomology G X
  conjugates {n : Type} [DecidableEq n] [Fintype n] (X : HodgeSystem n) (σ : GalC) :
    GeneratedCohomology G X → ∃ P, ConjugateComparison G σ X P
  exact {n : Type} [DecidableEq n] [Fintype n] (X : HodgeSystem n) (σ : GalC)
    (P Q : GL n ℂ) (h : ConjugateComparison G σ X P) :
    ConjugateComparison G σ X Q ↔ IsRationalPoint ℚ (P⁻¹ * Q)
  mhs {n : Type} [DecidableEq n] [Fintype n] (X : HodgeSystem n) :
    GeneratedCohomology G X → X.IsMHS id
  exists_comparison {n : Type} [DecidableEq n] [Fintype n] (X : HodgeSystem n) :
    GeneratedCohomology G X → ∃ (s : ℕ) (y : Fin s → ℂ) (c : (Fin s → ℂ) → Matrix n n ℂ), ComparisonGerm G X y c
  ofLocal {n : Type} [DecidableEq n] [Fintype n] (X : HodgeSystem n)
    {ι : Type} [Fintype ι] (y : ι → ℂ) (c : (ι → ℂ) → Matrix n n ℂ) :
    AnalyticAt ℂ c y → c y = X.P.val →
    (∀ᶠ z in nhds y, ∀ σ : GalC, Fixes σ qbar → σ ∘ y = z →
      ∃ P, ConjugateComparison G σ X P ∧ c z = P.val) →
    ComparisonGerm G X y c
  periods {n : Type} [DecidableEq n] [Fintype n] (X : HodgeSystem n)
    {ι : Type} [Fintype ι] (y : ι → ℂ) (c) :
    ComparisonGerm G X y c → GeneratedCohomology G X ∧ DifferentialConclusions X y c
  intrinsic
    {n : Type} [DecidableEq n] [Fintype n] (X : HodgeSystem n) {ι : Type} [Fintype ι] (y : ι → ℂ) (c)
    {m : Type} [DecidableEq m] [Fintype m] (Y : HodgeSystem m) {κ : Type} [Fintype κ] (z : κ → ℂ) (d)
    (b : Matrix m n ℂ) :
    ComparisonGerm G X y c → ComparisonGerm G Y z d →
    X.IsHom Y b →
    ∀ δ, b * discrepancy y c δ = discrepancy z d δ * b

end OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials
