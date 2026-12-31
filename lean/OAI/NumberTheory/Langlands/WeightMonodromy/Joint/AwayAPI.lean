module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Monodromy
public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.FinishLaw
public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.MeasureTheory.Langlands.HaarProb
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FRep.Symmetric
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Joint normalization and symmetric power moments: endpoints

Paper 7.

* `JointNormalization`, `JointEstimatePoly`: Corollary Z:joint including setup.
* `SymmetricBasics`, `SymmetricMoment`: Corollary Z:symmetric including setup.
* Chebyshev identities.

The statements work over any number field. In particular for ℚ, sums over
finite places are the sums over primes, with `v.q` the rational prime.
We use our fixed lifts of arithmetic Frobenius `v.aFrob`. In the prime
estimates the error bound is uniform in the frequency, with
`Frequency.envelope A t X = √X (1 + log X)^A (1 + log(2+|t|))`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open MeasureTheory.Langlands

open LAG Filter PNT
open scoped EndTopology

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-! ## Joint normalization -/

section

variable {I : Type} (ι : QpBar p ≃+* ℂ) (X : I → FRep (QpBar p) (AbsGal F))

/-- Adjoin cyclotomic character to list. -/
def withTate : Option I → FRep (QpBar p) (AbsGal F)
  | none => .tateLine F p 1
  | some i => X i

/-- Compared blocks. -/
def compared (i : Option I) : FRep ℂ (AbsGal F) := (withTate X i).map ι

/-- Common good places (excluding those over p). -/
def commonGood : Set (FinPlace F) :=
  {v | v.p.val ≠ p ∧ ∀ i, (X i).UnramifiedAt v}

/-- Normalizing weights (floor redundant). -/
def weights [PeriodRings] : Option I → ℤ
  | none => 2
  | some i => ⌊(X i).arithWeight⌋

end

/-- Setup of Z:joint: normalization to a conjugacy class in a maximal compact. -/
def JointNormalization [PeriodRings] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {I : Type} [Finite I] (ι : QpBar p ≃+* ℂ) (X : I → FRep (QpBar p) (AbsGal F)),
    (∀ i, (X i).Geometric) → (∀ i, (X i).Simple) →
    (∀ i, (X i).arithWeight = weights X (some i)) ∧
    commonGood X ∈ cofinite ∧
    Centered (compared ι X) (weights X) none ∧
    (∀ v ∈ commonGood X, PureAt (compared ι X) (weights X) none v.q v.aFrob) ∧
    (∃ K : Subgroup (G1 (compared ι X) none), MaximalCompact K) ∧
    ∀ K : Subgroup (G1 (compared ι X) none), MaximalCompact K →
      CompactForm K ∧
      (∀ v ∈ commonGood X, ∃ x : K, Represents (weights X) v.q v.aFrob x) ∧
      (∀ v ∈ commonGood X, ∀ x y : K, Represents (weights X) v.q v.aFrob x →
        Represents (weights X) v.q v.aFrob y → IsConj x y)

/-- We prove the estimate of Z:joint, and a variant with exponent specified. -/
inductive ErrorGrade
  | poly
  | two

abbrev ErrorGrade.quantifier (g : ErrorGrade) (P : (ℝ → ℝ → ℝ) → Prop) : Prop :=
  match g with
  | .poly => ∃ A, P (Frequency.envelope A)
  | .two => P twistedError

/-- Twisted prime estimate for continuous characters (and even continuous
elements of the span of all characters). -/
def CharacterLaw (g : ErrorGrade) {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    (s : Set (FinPlace F)) (k : FinPlace F → K) : Prop :=
  letI := borel K
  letI : BorelSpace K := ⟨rfl⟩
  ∀ P : K → ℂ, Continuous P → P ∈ Submodule.span ℂ (Set.range FRep.char) →
    g.quantifier fun E => ∃ C > 0, ∀ t X : ℝ, 1 ≤ X →
      ‖(∑ v ∈ (ideals F).through X,
          Real.log v.q • (s.indicator (P ∘ k) v * Complex.exp (Complex.I * t * Real.log v.q)))
        - (∫ y in (1 : ℝ)..X, Complex.exp (Complex.I * t * Real.log y)) *
          (∫ a, P a ∂haarProb K)‖ ≤ C * E t X

/-- Corollary Z:joint. Use with `JointNormalization`. The sum is restricted
to a cofinite subset `s` of the common good places. -/
def JointEstimateWith (g : ErrorGrade) [PeriodRings] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {I : Type} [Finite I] (ι : QpBar p ≃+* ℂ) (X : I → FRep (QpBar p) (AbsGal F)),
    (∀ i, (X i).Geometric) → (∀ i, (X i).Simple) →
    ∀ (K : Subgroup (G1 (compared ι X) none)) (hK : MaximalCompact K),
      ∀ s ∈ cofinite, s ⊆ commonGood X →
      ∀ k : FinPlace F → K,
        (∀ v ∈ s, Represents (weights X) v.q v.aFrob (k v)) →
        letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
        CharacterLaw g s k

def JointEstimatePoly [PeriodRings] := JointEstimateWith .poly
def JointEstimate [PeriodRings] := JointEstimateWith .two

def HasFixedCharacterLaw {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    (s : Set (FinPlace F)) (k : FinPlace F → K) : Prop :=
  CharacterLaw .two s k

/-! ## Chebyshev polynomials -/

section
open Polynomial Finset

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- Evaluation of the integral polynomial U_n of Paper 7 (Mathlib's `Chebyshev.S`). -/
def U (n : ℕ) (x : R) : R := aeval x (Chebyshev.S ℤ n)

variable (x : R)

@[simp] theorem U_zero : U 0 x = 1 := by simp [U]
@[simp] theorem U_one : U 1 x = x := by simp [U]

theorem U_add_two (n : ℕ) : U (n+2) x = x * U (n+1) x - U n x := by
  simp only [U, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [Chebyshev.S_add_two, map_sub, map_mul, aeval_X]

theorem map_U {F : Type*} [FunLike F R R'] [RingHomClass F R R']
    (f : F) (n : ℕ) : f (U n x) = U n (f x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h h' => rw [U_add_two, U_add_two (f x), map_sub, map_mul, h, h']

theorem U_step (i j : ℕ) :
    U (i+1) x * U (j+1) x = U (i+j+2) x + U i x * U j x := by
  induction i generalizing j with
  | zero => rw [U_zero, U_one, zero_add, U_add_two]; ring
  | succ i ih =>
    rw [show i+1+j = i+(j+1) by omega]
    linear_combination U (j+1) x * U_add_two x i + ih (j+1) - U (i+1) x * U_add_two x j

theorem U_mul (i j : ℕ) :
    U i x * U j x = ∑ a ∈ range (min i j + 1), U (i+j-2*a) x := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [U_step, show min (i+1) (j+1) = min i j + 1 by omega,
          sum_range_succ', mul_zero, Nat.sub_zero, add_comm _ (U (i+1+(j+1)) x),
          show i+1+(j+1) = i+j+2 by omega, ih]
      simp [Nat.mul_add]

variable {x}

theorem U_geo_step {y : R} (h : x * y = 1) (n : ℕ) :
    U (n+1) (x+y) = x * U n (x+y) + y ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [U_add_two, add_mul, add_sub_assoc, pow_succ y (n+1)]
    congr 1
    rw [ih, mul_add, ← mul_assoc, mul_comm y x, h]
    ring

theorem U_geo {y : R} (h : x * y = 1) (n : ℕ) :
    U n (x+y) = ∑ i ∈ range (n+1), x ^ i * y ^ (n-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', U_geo_step h, ih, Finset.mul_sum]
    simp [pow_succ', mul_assoc]

theorem U_scaled {a y : R} (h : (a*x) * (a*y) = 1) (n : ℕ) :
    U n (a * (x+y)) = a ^ n * ∑ i ∈ range (n+1), x ^ i * y ^ (n-i) := by
  rw [mul_add, U_geo h, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

end

/-! ## Symmetric powers -/

variable (ι : QpBar p ≃+* ℂ) (D : FRep (QpBar p) (AbsGal F))

/-- Hypotheses on D (Z:symmetric). -/
structure Binary [PeriodRings] : Prop where
  geometric : D.Geometric
  dim : D.dim = 2
  det : D.det = cycloPow F p 1
  dense : ZDense (QpBar p) (Set.range D.ρ.asGroupHom)

/-- Normalized trace `x_v`. -/
def x (v : FinPlace F) : ℂ :=
  ((v.q : ℝ) ^ ((-1 : ℝ) / 2)) • ι (D.aFrobTrace v)

/-- Setup of Z:symmetric. In particular `Binary` persists on restriction,
so we can evaluate moments over any extension. -/
def SymmetricBasics [PeriodRings] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (ι : QpBar p ≃+* ℂ) (D : FRep (QpBar p) (AbsGal F)), Binary D →
    (∀ {L : Type} [Field L] [NumberField L] (f : ClosureHom F L), Binary (D.galRes f)) ∧
    D.arithWeight = 1 ∧
    (∀ᶠ v in cofinite, D.Good v) ∧
    ∀ n : ℕ, (D.sym n).Simple ∧ (D.sym n).dim = n+1 ∧
      (D.sym n).Geometric ∧ (D.sym n).arithWeight = n ∧
      ∀ v, D.Good v →
        (U n (x ι D v)).im = 0 ∧
        ‖U n (x ι D v)‖ ≤ n + 1 ∧
        U n (x ι D v) =
          ((v.q : ℝ) ^ (-(n : ℝ) / 2)) • ι ((D.sym n).aFrobTrace v)

/-- Dyadic estimate of Z:symmetric with finite quotient. -/
def Dyadic (s : Set (FinPlace F)) : Prop :=
  ∀ {Γ : Type} [Group Γ] [Fintype Γ]
    (f : AbsGal F →* Γ), Function.Surjective f → IsOpen (f.ker : Set (AbsGal F)) →
    ∀ c : Γ → ℂ, (∀ a b, IsConj a b → c a = c b) →
    ∀ n : ℕ,
    let w := s.indicator fun v => c (f v.aFrob) * U n (x ι D v)
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ t : ℝ,
      ‖(∑ v ∈ ((ideals F).through (2*X)).filter (fun v => X < v.q),
          Real.log v.q • (w v * Complex.exp (Complex.I * t * Real.log v.q)))
        - (if n = 0 then (∑ g, c g) / Fintype.card Γ else 0) *
          (∫ y in X..2*X, Complex.exp (Complex.I * t * Real.log y))‖ ≤ C * Frequency.envelope A t X

open scoped Topology

/-- Second moment of Z:symmetric. -/
def Moment (s : Set (FinPlace F)) : Prop :=
  ∀ (t : Finset ℕ) (b : ℕ → ℝ),
    let P (z : ℂ) := ∑ n ∈ t, b n • U n z
    let w (σ : ℝ) (v : FinPlace F) :=
      s.indicator (fun v => ‖P (x ι D v)‖ ^ 2) v / (v.q : ℝ) ^ σ
    (∀ σ > 1, Summable (w σ)) ∧
    (fun σ => (∑' v, w σ v) -
      (∑ n ∈ t, b n ^ 2) * Real.log (1/(σ-1))) =O[𝓝[>] 1] (fun _ => (1 : ℝ))

/-- Corollary Z:symmetric. We allow removal of any fixed finite set (so one
can omit all bad places and all places ramified in the finite quotient). -/
def SymmetricMoment [PeriodRings] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (ι : QpBar p ≃+* ℂ) (D : FRep (QpBar p) (AbsGal F)), Binary D →
    ∀ s ∈ cofinite, Dyadic ι D s ∧ Moment ι D s

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
