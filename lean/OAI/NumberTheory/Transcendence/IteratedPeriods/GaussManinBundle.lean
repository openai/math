module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyCalibration
public import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler

/-!
# The Gauss–Manin connection on a de Rham bundle

Relative de Rham cohomology is equipped with its Hodge filtration and
Gauss–Manin connection. The connection describes differentiation of
periods in a locally constant Betti frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry Cell Geo Module

variable {ι : Type}

/-! ## Our coordinates -/

namespace RationalPrincipalOpen

variable (B : RationalPrincipalOpen ι)

open KaehlerDifferential

lemma exists_differentialBasis : ∃ b : Basis ι B.R Ω[B.R⁄ℚ], ∀ i, b i = D ℚ B.R (B.coordinate i) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := B.R) (Submonoid.powers B.poly)
  have bc := (isBaseChange_of_formallyEtale ℚ (MvPolynomial ι ℚ) B.R).isBC
  refine ⟨bc.basis (mvPolynomialBasis ℚ ι), fun i => ?_⟩
  rw [IsBC.basis_apply, mvPolynomialBasis_apply, map_D]; rfl

/-- The basis of differentials. -/
def differentialBasis : Basis ι B.R Ω[B.R⁄ℚ] := B.exists_differentialBasis.choose

theorem differentialBasis_apply (i : ι) : B.differentialBasis i = D ℚ B.R (B.coordinate i) :=
  B.exists_differentialBasis.choose_spec i

/-- Partial derivative. -/
def partialDerivative (i : ι) : Derivation ℚ B.R B.R := (B.differentialBasis.coord i).compDer (D ℚ B.R)

lemma partialDerivative_coordinate [DecidableEq ι] (i j : ι) :
    B.partialDerivative i (B.coordinate j) = if j = i then 1 else 0 := by
  change B.differentialBasis.repr (D ℚ B.R _) i = _
  rw [← differentialBasis_apply, Basis.repr_self, Finsupp.single_apply]

end RationalPrincipalOpen

/-! ## de Rham bundle and filtration -/

variable {B : RationalPrincipalOpen ι}

def deRhamFiltration {A : Type} [CommRing A] (X : Cell (SchFT A)) (d p : ℤ) : Submodule A (X.HN d) :=
  ((X.cohNat (Ninc A p)).HLinear (cohNat_linear (naiveMap_linear _)) d).range

abbrev CohomologyFamily.Fdr (X : CohomologyFamily B) : ℤ → Submodule B.R X.HN := deRhamFiltration X.cell X.d

/-- Relative de Rham hypercohomology bundle, Hodge filtration by
form degree. Finite projective (also the quotients: this expresses
that the filtration is by subbundles). RationalPrincipalOpen change to arbitrary
affines. Period identification on fibers. -/
structure DeRhamBundle (X : CohomologyFamily B) : Prop where
  finite : Module.Finite B.R X.HN
  projective : Projective B.R X.HN
  anti : Antitone X.Fdr
  top : ∃ p, X.Fdr p = ⊤
  bot : ∃ p, X.Fdr p = ⊥
  subbundle (p) : Projective B.R (X.HN ⧸ X.Fdr p)
  bc {A : Type} [CommRing A] {σ : B.R →+* A}
    {Y : Cell (SchFT A)} (f : Along Y X.cell (Sp.map σ)) (c : f.IsCart) :
    IsBC σ (f.pullN X.d) ∧
      ∀ p, (X.Fdr p).spanMap (f.pullN X.d) = deRhamFiltration Y X.d p

  per (x : B.domain) : IsBC (B.evaluate x) (X.period x)
  spans_F (x : B.domain) (p) :
    (X.Fdr p).spanMap (X.period x) = CohomologyFiber.F X.cell (B.toPoint x) X.d p

/-! ## Connection -/

variable {n : Type} [Fintype n]

open Classical in
def CohomologyFamily.coords (X : CohomologyFamily B) {x : B.domain} (b : X.Mark n x) : X.HB x ℂ →ₗ[ℂ] (n → ℂ) :=
  if h : Function.Bijective (X.vec b) then
    (LinearEquiv.ofBijective (X.vec b) h).symm.toLinearMap else 0

def CohomologyFamily.periodCoordinates (X : CohomologyFamily B) {x : B.domain} (b : X.Mark n x) : X.HN →ₛₗ[B.evaluate x] (n → ℂ) :=
  (X.coords b).comp (X.period x)

open Classical in
/-- de Rham section compared to Betti in the marking. -/
def CohomologyFamily.Patch.sectionPeriods {X : CohomologyFamily B} {U : Set (ι → ℂ)}
    (p : X.Patch n U) (s : X.HN) (x : ι → ℂ) : n → ℂ :=
  if h : x ∈ U then X.periodCoordinates (p.b ⟨x, h⟩) s else 0

variable [Fintype ι]

/-- Gauss-Manin: the connection induced by Betti comparison. -/
structure IsGaussManin (X : CohomologyFamily B) (D : ι → X.HN →+ X.HN) : Prop where
  analytic {n : Type} [Fintype n] {U : Set (ι → ℂ)}
    (p : X.Patch n U) (s : X.HN) :
    AnalyticOnNhd ℂ (p.sectionPeriods s) U
  deriv {n : Type} [Fintype n] {U : Set (ι → ℂ)}
    (p : X.Patch n U) (s : X.HN) (x : U) (v : ι → ℂ) :
    fderiv ℂ (p.sectionPeriods s) x.val v =
      ∑ i, v i • X.periodCoordinates (p.b x) (D i s)

/-- Leibniz, flatness, transversality, frame matrix. -/
structure GaussManinLaws (X : CohomologyFamily B) (D : ι → X.HN →+ X.HN) : Prop where
  leibniz (i a s) : D i (a • s) = B.partialDerivative i a • s + a • D i s
  flat (i j s) : D i (D j s) = D j (D i s)
  filtered (i p) {s} : s ∈ X.Fdr p → D i s ∈ X.Fdr (p-1)
  conn {n : Type} [DecidableEq n] [Fintype n] (e : X.Frame n)
    (i j k) : X.connection e i j k = e.repr (D i (e k)) j

structure GaussManinComparison (X : CohomologyFamily B) : Prop extends DeRhamBundle X where
  gm_exists : ∃! D, IsGaussManin X D
  good (D) : IsGaussManin X D → GaussManinLaws X D

def GaussManinTheory : Prop :=
  ∀ {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι} (X : CohomologyFamily B), GaussManinComparison X

end OAI.NumberTheory.Transcendence.IteratedPeriods
