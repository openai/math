module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Charts

/-!
# Local comparison charts for Legendre curves

Schanuel §18. We use short Weierstrass coordinates
`x = u - (1+λ)/3`, `y = v`; see `coordinate_change`.
A chart means **any** continuous local exists_horizontalBranch of the actual
Betti-to-de Rham comparison, for the rational H¹, computed in the
specified algebraic basis `ω = dx/(2y)` and `-xω`. The normalization
uses actual pullback to affine de Rham cohomology to specify classes
in projective cohomology (`EllipticCohomologyFrame.Normalized`).

This way of specifying a local exists_horizontalBranch (rather than building a global
marking sheaf first) works because the ambiguities are only rational:
any two continuous branches differ locally by eventually_comparison_eq_mul change of
marking. We prove this, coverage of every point with every rational
marking, and horizontality for the chosen connection, in the
infrastructure. Thus we specify the local analytic comparison system
directly as a multivalued matrix of actual pointwise comparison in
an algebraic frame, with all continuous choices of rational marking;
any classical family yielding such comparison matrices gives the
same system (eventually_comparison_eq_mul transitions). We do not take a topological
fiber bundle or global parallel transport as data here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre

open EllipticCohomologyFrame

variable {K : Type} [Field K]

def IsSmoothParameter (z : K) : Prop := z ≠ 0 ∧ z ≠ 1

def a (z : K) := (z^2-z+1)/3
def b (z : K) := (z+1)*(2-z)*(2*z-1)/27

def g₂ (z : K) := 4 * a z
def g₃ (z : K) := -4 * b z

def jInvariant (z : K) := 256 * (z^2-z+1)^3 / (z*(z-1))^2

open WeierstrassCurve in
def curve (z : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, -a z, b z⟩

section
variable [CharZero K]

open WeierstrassCurve in
/-- The equation in homogeneous coordinates: this is literally the
Legendre plane cubic, after shearing coordinates over K. -/
lemma coordinate_change (z u w : K) :
    let x := u - (z+1)*w/3
    x^3 - a z * x * w^2 + b z * w^3 = u*(u-w)*(u-z*w) := by
  unfold a b; ring

open WeierstrassCurve in
lemma curve_discriminant (z : K) : (curve z).Δ = 16 * (z*(z-1))^2 := by
  simp only [curve, Δ, b₂, b₄, b₆, b₈, a, b]
  ring

def short (z : K) (hz : IsSmoothParameter z) : ShortWeierstrassModel K :=
  { a := a z, b := b z,
    ell := by
      change (curve z).IsElliptic
      constructor
      rw [curve_discriminant]
      exact IsUnit.mk0 _ (mul_ne_zero (by norm_num) (pow_ne_zero _
        (mul_ne_zero hz.1 (sub_ne_zero.mpr hz.2)))) }

end

def parameterCoordinates (z : ℂ) : Fin 2 → ℂ := ![z, (z*(z-1))⁻¹]

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

open MvPolynomial in
/-- `A` in `∇ = d+A` with respect to the algebraic basis.
The index 0 denotes `dλ`. -/
def connection : Fin 2 → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) qbar) :=
  let u := X 1 * (1 - 2 * X 0) * MvPolynomial.C ((6 : qbar)⁻¹)
  let v := X 1 * MvPolynomial.C ((2 : qbar)⁻¹)
  let w := X 1 * (X 0^2 - X 0 + 1) * MvPolynomial.C ((18 : qbar)⁻¹)
  ![!![u,w; -v,-u], 0]

def IsComparisonMatrix (z : ℂ) (M : Mat) : Prop :=
  ∃ (hz : IsSmoothParameter z) (r : (short z hz).cell.Frames (RingHom.id _) 1 (Fin 2)),
    IsNormalizedBasis _ r.d ∧ M = r.period.val

/-- Continuous choice of comparison matrices on an open subset
of the λ-line. -/
structure ComparisonBranch where
  dom : Set ℂ
  comparisonMatrix : ℂ → Mat
  isOpen : IsOpen dom
  continuous : ContinuousOn comparisonMatrix dom
  comparison : ∀ z ∈ dom, IsComparisonMatrix z (comparisonMatrix z)

lemma ComparisonBranch.good (B : ComparisonBranch) {z} (hz : z ∈ B.dom) : IsSmoothParameter z :=
  (B.comparison z hz).choose

abbrev ComparisonBranch.chart (B : ComparisonBranch) : Chart where
  B := Fin 2
  R := Fin 2
  dom := parameterCoordinates '' B.dom
  comparison x := B.comparisonMatrix (x 0)
  conn := connection

def charts : Set Chart := Set.range ComparisonBranch.chart

end OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre

/-! ## ComparisonMatrices and analytic infrastructure for Legendre -/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre

open EllipticCohomologyFrame Matrix Module

abbrev RationalMarkingChange := GL (Fin 2) ℚ

abbrev markingChangeMatrix (m : RationalMarkingChange) : Mat := m.val.map (algebraMap ℚ ℂ)

open MixedTate.Elliptic in
def IsPeriodTable (z : ℂ) (T : Mat) : Prop :=
  ∃ (L : _root_.PeriodPair) (q : Fin 2 → ℂ), L.g₂ = g₂ z ∧ L.g₃ = g₃ z ∧
    Quasis L q ∧ T = quasiTable L q

def connectionAt (z : ℂ) : Mat :=
  (connection 0).map (MvPolynomial.aeval (parameterCoordinates z))

def HorizontalAt (c : ℂ → Mat) (z : ℂ) : Prop :=
  ∀ i k, HasDerivAt (fun y => c y i k) (-(connectionAt z * c z) i k) z

open Topology Filter

/-- Local period functions. -/
def LocalSolutions : Prop :=
  ∀ z, IsSmoothParameter z → ∃ T : ℂ → Mat, ∀ᶠ y in 𝓝 z,
    IsPeriodTable y (T y) ∧ HorizontalAt (fun t => (T t)⁻¹ᵀ) y

/-- IsComparisonMatrix matrices form a marking torsor, with no dependence
on the field used to present the curve. -/
structure ComparisonMatrices : Prop where
  nonempty {z : ℂ} : IsSmoothParameter z → ∃ M, IsComparisonMatrix z M
  table {z : ℂ} : IsSmoothParameter z → ∀ {T}, IsPeriodTable z T → IsComparisonMatrix z T⁻¹ᵀ
  mul_marking {z : ℂ} {M} : IsComparisonMatrix z M → ∀ m, IsComparisonMatrix z (M * markingChangeMatrix m)
  transitive {z : ℂ} {M M'} : IsComparisonMatrix z M → IsComparisonMatrix z M' →
    ∃ m, M' = M * Legendre.markingChangeMatrix m
  realize {K : Type} [Field K] [CharZero K]
    (σ : K →+* ℂ) {z : K} (hz : IsSmoothParameter z) :
    let S := short z hz
    ∃ d : Basis (Fin 2) K (S.cell.HD 1),
      (∀ d', IsNormalizedBasis S d' ↔ d' = d) ∧ S.cell.FD 1 1 = K ∙ d 0 ∧
      ∀ M, IsComparisonMatrix (σ z) M ↔
        ∃ r : S.cell.Frames σ 1 (Fin 2), r.d = d ∧ M = r.period.val

/-- All branches give bona fide comparison charts; all markings
occur, with ordinary eventually_comparison_eq_mul transition. -/
structure ComparisonCharts : Prop where
  pointwise : ComparisonMatrices
  through {z : ℂ} {M} : IsComparisonMatrix z M → ∃ B : ComparisonBranch, z ∈ B.dom ∧ B.comparisonMatrix z = M
  eventually_comparison_eq_mul {z : ℂ} (B B' : ComparisonBranch) : z ∈ B.dom → z ∈ B'.dom →
    ∃ m, ∀ᶠ y in 𝓝 z, B'.comparisonMatrix y = B.comparisonMatrix y * markingChangeMatrix m
  analytic (B : ComparisonBranch) : ∀ i k, AnalyticOnNhd ℂ (fun y => B.comparisonMatrix y i k) B.dom
  horizontal (B : ComparisonBranch) : B.chart.Horizontal

end OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre
