module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

public import OAI.NumberTheory.Transcendence.Arith.Exponent.Defs
public import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Minpoly
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Sharp approximation: definitions

Statements at fixed fields of coefficients for the section
“Sharp approximation and the rank of evaluation” in the sharp
approximation paper.

`MinResult` and `PolynomialApprox` package up minimum and
exponent conclusions. For the ordinary exponent we use the infinitely-many
convention. Thus when asserting the ordinary exponent of a list is
its rational rank minus one, we take that exponent positive. Thus,
for example, we read ordinary polynomial exponents on lists of all
monomials with degree and number of variables positive; the case of
constants alone would not give this ordinary exponent. The minimum
estimates themselves
do not need this positivity condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

open Arith Filter Module Polynomial

/-- The minimum is H^(-w+o(1)), and exponents. In particular it
exists for all large H, as we have both finiteness and nonemptiness. -/
structure MinResult {α : Type} (P : α → Prop) (height error : α → ℝ) (w : ℝ) : Prop where
  finite (H : ℝ) : {x | P x ∧ height x ≤ H}.Finite
  asymptotic : HasMinAsymptotic P height error w
  ordinary (hw : 0 < w) : ordinaryExponent P height error = w
  uniform : uniformExponent P height error = w
  ordinaryWeak (hw : 0 < w) : ordinaryExponentWeak P height error = w
  uniformWeak : uniformExponentWeak P height error = w

/-! ## Rank formula -/

namespace Rank

variable {m n : Type} [Fintype n] (A : Matrix m n ℝ)

def applyQ : (n → ℚ) →ₗ[ℚ] (m → ℝ) :=
  (A.mulVecLin.restrictScalars ℚ).comp
    (LinearMap.pi fun i ↦ (Algebra.linearMap ℚ ℝ).comp (LinearMap.proj i))

/-- K in the rank theorem. -/
def kernel : Submodule ℚ (n → ℚ) := (applyQ A).ker

/-- Real rank on a rational subspace. -/
def rank (W : Submodule ℚ (n → ℚ)) : ℕ :=
  finrank ℝ (Submodule.span ℝ ((applyQ A) '' (W : Set (n → ℚ))))

def ratio (W : Submodule ℚ (n → ℚ)) : ℝ :=
  ((finrank ℚ W : ℝ) - finrank ℚ (kernel A)) / (rank A W) - 1

def ratios : Set ℝ :=
  {r | ∃ W : Submodule ℚ (n → ℚ), kernel A < W ∧ r = ratio A W}

/-- ω in the rank theorem. -/
def exponent : ℝ := sSup (ratios A)

def value (x : n → ℤ) : m → ℝ := A.mulVec (fun i ↦ x i)

structure Conclusion [Fintype m] : Prop where
  greatest : IsGreatest (ratios A) (exponent A)
  nonneg : 0 ≤ exponent A
  minResult : MinResult (fun x ↦ value A x ≠ 0) norm (fun x ↦ ‖value A x‖) (exponent A)
  discrete (h : exponent A = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, value A x ≠ 0 → c ≤ ‖value A x‖

end Rank

/-- Small nonzero values (`thm:rank`). -/
def RankLaw (E : IntermediateField ℚ ℝ) : Prop :=
  ∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ),
    A ≠ 0 → (∀ i j, A i j ∈ E) → Rank.Conclusion A

/-! ## List laws -/

variable {ι : Type}

def rationalRank {K : Type} [Field K] [CharZero K] (y : ι → K) : ℕ :=
  finrank ℚ (Submodule.span ℚ (Set.range y))

def combination {K : Type} [Ring K] [Fintype ι] (y : ι → K) (x : ι → ℤ) : K :=
  ∑ i, (x i : K) * y i

def ListResult [Fintype ι] (y : ι → ℝ) (w : ℝ) : Prop :=
  MinResult (fun x ↦ combination y x ≠ 0) norm (fun x ↦ |combination y x|) w

section
variable [Fintype ι]

/-- ‖q θ - p‖ minimized over p. -/
def simError (θ : ι → ℝ) (q : ℤ) : ℝ :=
  Metric.infDist ((q : ℝ) • θ) (Set.range fun p : ι → ℤ ↦ (fun i ↦ (p i : ℝ)))

/-- Simultaneous approximation (ordinary exponent uses infinitely
many positive integer denominators). -/
structure Simultaneous (θ : ι → ℝ) (w : ℝ) : Prop where
  least (q : ℤ) :
    IsLeast (Set.range fun p : ι → ℤ ↦ ‖fun i ↦ (q : ℝ) * θ i - p i‖) (simError θ q)
  pos {q : ℤ} : 1 ≤ q → 0 < simError θ q
  minResult : MinResult (fun q : ℤ ↦ 1 ≤ q) (fun q ↦ q) (simError θ) w
  ordinary : ordinaryExponent (fun q : ℤ ↦ 1 ≤ q) (fun q ↦ q) (simError θ) = w

end

/-- Lists and simultaneous approximation (`cor:lists`). -/
structure ListLaw (E : IntermediateField ℚ ℝ) : Prop where
  linear {ι : Type} [Fintype ι] (y : ι → ℝ) (hy : y ≠ 0) (hmem : ∀ i, y i ∈ E) :
    ListResult y (rationalRank y - 1)
  independent {ι : Type} [Fintype ι] [Nonempty ι] (y : ι → ℝ)
      (hy : LinearIndependent ℚ y) (hmem : ∀ i, y i ∈ E) :
    ListResult y ((Fintype.card ι : ℝ) - 1)
  simultaneous {ι : Type} [Fintype ι] (θ : ι → ℝ) (hmem : ∀ i, θ i ∈ E)
      (s : ℕ) (hs : 0 < s) (hr : rationalRank (fun i : Option ι ↦ i.elim 1 θ) = s + 1) :
    Simultaneous θ (1 / s)

/-! ## Fixed monomials -/

def mvHeight (f : MvPolynomial ι ℤ) : ℝ :=
  ⨆ i, ‖MvPolynomial.coeff i f‖

def monomialValues {K : Type} [Field K] (S : Finset (ι →₀ ℕ)) (y : ι → K) (m : S) : K :=
  m.val.prod (fun i k ↦ y i ^ k)

/-- Polynomial-list consequences: ordinary exponent for positive
predicted exponent, uniform exponent and minimum law. -/
structure MVLaw (E : IntermediateField ℚ ℝ) : Prop where
  height {ι : Type} (f : MvPolynomial ι ℤ) :
    IsGreatest (Set.range fun i ↦ ‖MvPolynomial.coeff i f‖) (mvHeight f)
  supported {ι : Type} (S : Finset (ι →₀ ℕ)) (y : ι → ℝ)
      (hmem : ∀ i, y i ∈ E) (hy : monomialValues S y ≠ 0) :
    MinResult (fun f ↦ f.support ⊆ S ∧ MvPolynomial.aeval y f ≠ 0)
      mvHeight (fun f ↦ |MvPolynomial.aeval y f|)
      (rationalRank (monomialValues S y) - 1)
  independent {ι : Type} [Fintype ι] (y : ι → ℝ)
      (hy : AlgebraicIndependent ℚ y) (hmem : ∀ i, y i ∈ E) (d : ℕ) :
    MinResult (fun f ↦ f ≠ 0 ∧ f.totalDegree ≤ d)
      mvHeight (fun f ↦ |MvPolynomial.aeval y f|)
      (((Fintype.card ι + d).choose d : ℝ) - 1)
  independentSupported {ι : Type} (S : Finset (ι →₀ ℕ)) (hS : S.Nonempty)
      (y : ι → ℝ) (hy : AlgebraicIndependent ℚ y) (hmem : ∀ i, y i ∈ E) :
    MinResult (fun f ↦ f ≠ 0 ∧ f.support ⊆ S)
      mvHeight (fun f ↦ |MvPolynomial.aeval y f|) (S.card - (1 : ℝ))

/-- Complex lower bound (as used for tuples of logarithms). -/
def ComplexMVLaw (E : IntermediateField ℚ ℂ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (y : ι → ℂ), AlgebraicIndependent ℚ y → (∀ i, y i ∈ E) →
    ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ f : MvPolynomial ι ℤ, f ≠ 0 → f.totalDegree ≤ d →
      C * mvHeight f ^ (1 - ((Fintype.card ι + d).choose d : ℝ) - ε) ≤
        ‖MvPolynomial.aeval y f‖

/-! ## Real-target consequences -/

/-- Polynomial approximation conclusions at a transcendental argument. -/
structure PolynomialApprox (x : ℂ) (d : ℕ) (w : ℝ) : Prop where
  minResult : MinResult (fun f : ℤ[X] ↦ f ≠ 0 ∧ f.natDegree ≤ d)
    supNorm (fun f ↦ ‖aeval x f‖) w
  ordinary : mahlerExponent x d = w
  uniform : mahlerUniformExponent x d = w

/-- Headline real approximation conclusions, including Mahler type,
irrationality exponent and λ_d (via `Simultaneous`). -/
structure Headline (x : ℝ) : Prop where
  transcendental : Transcendental ℚ x
  poly (d : ℕ) (hd : 1 ≤ d) : PolynomialApprox x d d
  sNumber : IsSNumber x
  type_one : mahlerType x = 1
  irrExponent : irrationalityExponent x = 2
  simultaneous (d : ℕ) (hd : 1 ≤ d) :
    Simultaneous (fun i : Fin d ↦ x ^ (i.val + 1)) (1 / d)

/-- The real theorem as in `thm:pi`, and irrationality exponent. -/
structure RealLaw (E : IntermediateField ℚ ℝ) : Prop where
  headline (x : ℝ) (hx : x ∈ E) (ht : Transcendental ℚ x) : Headline x
  irrational (x : ℝ) (hx : x ∈ E) (hi : Irrational x) : irrationalityExponent x = 2

/-- Real algebraic irrationals. -/
def RealAlgebraicLaw : Prop :=
  ∀ (x : ℝ), Irrational x → IsAlgebraic ℚ x → ∀ (d : ℕ), 1 ≤ d →
    let w := (min (minpoly ℚ x).natDegree (d+1) : ℝ) - 1
    MinResult (fun f : ℤ[X] ↦ aeval x f ≠ 0 ∧ f.natDegree ≤ d) supNorm (fun f ↦ |aeval x f|) w ∧
      mahlerExponent x d = w ∧ mahlerUniformExponent x d = w

/-- Elementary side of polynomial approximation. -/
def DirichletLaw : Prop :=
  ∀ (x : ℂ), Transcendental ℚ x → ∀ (d : ℕ),
    let w : ℝ := if x.im = 0 then d else ((d+1 : ℝ) / 2 - 1)
    (∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ d ∧ f.supNorm ≤ H ∧ ‖aeval x f‖ ≤ C * H ^ (-w)) ∧
    (0 < w → (w : EReal) ≤ mahlerExponent x d)

/-! ## Approximation by algebraic numbers -/

section
variable {K : Type} [NormedField K] [CharZero K]

def boundedDegree (K : Type) [Field K] [CharZero K] (d : ℕ) : Set K :=
  {a | IsAlgebraic ℚ a ∧ (minpoly ℚ a).natDegree ≤ d}

def exactDegree (K : Type) [Field K] [CharZero K] (d : ℕ) : Set K :=
  {a | IsAlgebraic ℚ a ∧ (minpoly ℚ a).natDegree = d}

/-- Koksma exponent for an approximation problem.
Specialize K to ℝ or (for nonreal x) ℂ, S to `boundedDegree K d` for w*_d. -/
def koksma (x : K) (S : Set K) : EReal :=
  ⨆ w : ℝ, ⨆ (_ : {a | a ∈ S ∧ a ≠ x ∧ dist x a ≤ naiveHeight a ^ (-1-w)}.Infinite),
    (w : EReal)

/-- Uniform Koksma exponent. -/
def koksmaUniform (x : K) (S : Set K) : EReal :=
  ⨆ w : ℝ, ⨆ (_ : ∀ᶠ H : ℝ in atTop, ∃ a ∈ S, a ≠ x ∧ naiveHeight a ≤ H ∧
      dist x a ≤ (naiveHeight a)⁻¹ * H ^ (-w)),
    (w : EReal)

structure Nearest (x : K) (S : Set K) (w : ℝ) : Prop where
  finite (H : ℝ) : {a | a ∈ S ∧ naiveHeight a ≤ H}.Finite
  asymptotic : HasMinAsymptotic (· ∈ S) naiveHeight (dist x) (1+w)
  ordinary : koksma x S = w
  uniform : koksmaUniform x S = w

end

structure KoksmaLe : Prop where
  real (x : ℝ) (ht : Transcendental ℚ x) (d : ℕ) :
    koksma x (boundedDegree ℝ d) ≤ mahlerExponent x d
  complex (x : ℂ) (ht : Transcendental ℚ x) (d : ℕ) :
    koksma x (boundedDegree ℂ d) ≤ mahlerExponent x d

/-! ## Nonreal approximation -/

/-- Dependence of 1, z + z̅, and |z|² over ℚ. -/
def relation (z : ℂ) : Prop :=
  ∃ a b c : ℚ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    a + (b : ℝ) * (2 * z.re) + c * ‖z‖ ^ 2 = 0

open Classical in
def complexExponent (z : ℂ) (d : ℕ) : ℝ :=
  if Even d ∧ relation z then (d : ℝ) / 2 else ((d : ℝ) - 1) / 2

structure NonrealConclusion (z : ℂ) (d : ℕ) (w : ℝ) : Prop where
  poly : PolynomialApprox z d w
  bounded : Nearest z (boundedDegree ℂ d) w
  exactDegree : Nearest z (exactDegree ℂ d) w

/-- Nonreal approximation (`thm:complex`). -/
def ComplexLaw (E : IntermediateField ℚ ℂ) : Prop :=
  ∀ z ∈ E, z.im ≠ 0 → Transcendental ℚ z →
    ∀ d : ℕ, 2 ≤ d → NonrealConclusion z d (complexExponent z d)

/-- Description of the exceptional locus. -/
def LinesCircles : Prop :=
  ∀ z : ℂ, z.im ≠ 0 →
    (relation z ↔ (∃ a : ℚ, z.re = a) ∨ (∃ a b : ℚ, 0 < b ∧ ‖z-a‖ ^ 2 = b))

/-! ## Approximation for forms on varieties and algebraic extensions -/

/-- `prop:form-bound`.
We specify projective algebraic sets in homogeneous coordinates.
Equations are homogeneous over ℚ, and as usual dimension ≤ ℓ means
Krull dimension of the homogeneous coordinate ring ≤ ℓ+1. No need to
take the full ideal of the variety: we allow any homogeneous equations
and impose such a bound on the quotient by these equations.
-/
def FormLaw (E : IntermediateField ℚ ℂ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (V : Set (MvPolynomial ι ℚ)) (ℓ : ℕ),
    (∀ f ∈ V, ∃ n, f.IsHomogeneous n) →
    ringKrullDim (MvPolynomial ι ℚ ⧸ (Ideal.span V)) ≤ (ℓ+1) →
    ∀ (B : MvPolynomial ι E) (s : ℕ), 1 ≤ s → B.IsHomogeneous s →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ι → ℤ, x ≠ 0 →
        (∀ f ∈ V, MvPolynomial.eval (fun i ↦ (x i : ℚ)) f = 0) →
        let y : ℂ := MvPolynomial.aeval (fun i ↦ (x i : ℂ)) B
        y ≠ 0 → C * ‖x‖ ^ (-(s : ℝ) * ℓ - ε) ≤ ‖y‖

open scoped ComplexConjugate IntermediateField

/-- The distinguished embeddings: fixing the tuple or sending it to
its conjugate. -/
def distinguished (E : IntermediateField ℚ ℂ) (u : ι → ℂ) :
    Set ((IntermediateField.adjoin E (Set.range u)) →ₐ[E] ℂ) :=
  let L := IntermediateField.adjoin E (Set.range u)
  let v (i) : L := ⟨u i, IntermediateField.subset_adjoin E _ ⟨i,rfl⟩⟩
  {σ | (∀ i, σ (v i) = u i) ∨ (∀ i, σ (v i) = conj (u i))}

/-- `cor:algebraic-extension`. -/
structure ExtensionLaw (E : IntermediateField ℚ ℂ) : Prop where
  linear {ι : Type} [Fintype ι] (y : ι → ℂ) (i₀ : ι)
      (halg : ∀ i, IsAlgebraic E (y i)) (hne : y i₀ ≠ 0) :
    let u := fun i ↦ y i / y i₀
    let k := (distinguished E u).ncard
    let e := finrank E (IntermediateField.adjoin E (Set.range u))
    0 < k ∧ k ≤ e ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x : ι → ℤ, combination y x ≠ 0 →
        C * ‖x‖ ^ (1 - (e : ℝ) * rationalRank y / k - ε) ≤ ‖combination y x‖
  poly (x : ℂ) (ht : Transcendental ℚ x) (ha : IsAlgebraic E x) :
    let e := (minpoly E x).natDegree
    IsSNumber x ∧ ∀ d, mahlerExponent x d ≤ (((e : ℝ) * (d + 1 : ℝ) - 1 : ℝ) : EReal)

/-! ## Explicit examples -/

def PiHeadline : Prop := Headline Real.pi

structure ComplexExamples : Prop where
  Ipi (d : ℕ) (hd : 2 ≤ d) : NonrealConclusion (Complex.I * Real.pi) d ((d/2 : ℕ) : ℝ)
  piI (d : ℕ) (hd : 2 ≤ d) : NonrealConclusion (Real.pi + Complex.I) d (((d : ℝ)-1)/2)

/-! ## Minimum convention -/

/-- Unpacking the notation used in `MinResult` and `Nearest`, the actual
minimum eventually exists and has the specified asymptotic. -/
theorem minimum_of_finite_of_hasMinAsymptotic {α : Type} {P : α → Prop}
    {height error : α → ℝ} {w : ℝ}
    (hfin : ∀ H, {x | P x ∧ height x ≤ H}.Finite)
    (hasymp : HasMinAsymptotic P height error w) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
      ∃ m, IsLeast (error '' {x | P x ∧ height x ≤ H}) m ∧
        H ^ (-w - ε) ≤ m ∧ m ≤ H ^ (-w + ε) := by
  intro ε hε
  filter_upwards [hasymp ε hε] with H h
  obtain ⟨lo, x, hx, hxH, hi⟩ := h
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image _ error (hfin H) ⟨x, hx, hxH⟩
  refine ⟨error y, ⟨⟨y, hy, rfl⟩, ?_⟩, lo y hy.1 hy.2, (hmin x ⟨hx,hxH⟩).trans hi⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hmin z hz

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
