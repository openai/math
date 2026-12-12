module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.Modularity.EC.Charts
public import OAI.NumberTheory.Transcendence.Geo.Log.SecBC
public import OAI.NumberTheory.Transcendence.Deep.Leading.DlogD
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QuasiSpec

/-!
# Normalized frames of short Weierstrass curves

The affine differential characterized by dx = 2yω and dy = (3x² − a)ω
specifies a de Rham frame via ω and −xω. Calibration relates the normalized
frame and its Hodge line to the periods and quasiperiods of a matching lattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame

open Modularity Matrix Module
open Cell

structure ShortWeierstrassModel (K : Type) [Field K] where
  a : K
  b : K
  ell : (⟨0, 0, 0, -a, b⟩ : WeierstrassCurve K).IsElliptic

variable {K : Type} [Field K]

/-- The elliptic curve in short form y²=x³−ax+b. -/
def ShortWeierstrassModel.ellipticCurve (s : ShortWeierstrassModel K) : EC K :=
  @EC.mk _ _ ⟨0, 0, 0, -s.a, s.b⟩ s.ell

abbrev ShortWeierstrassModel.cell (s : ShortWeierstrassModel K) := single s.ellipticCurve.scheme

/-- Invariants matched to the lattice. We will use x=℘, y=℘'/2. -/
def MatchesLattice (s : ShortWeierstrassModel K) (σ : K →+* ℂ) (L : _root_.PeriodPair) : Prop :=
  L.g₂ = 4 * σ s.a ∧ L.g₃ = -4 * σ s.b

section
open AlgebraicGeometry CategoryTheory Geo LogFam

abbrev R (X : SchFT K) := Γ(X.X, ⊤)
abbrev coeff (X : SchFT K) : K →+* R X := Sp.adj X.π
abbrev diff (X : SchFT K) := rd (coeff X)
abbrev ingo (X : SchFT K) := (toNΓ X).f 1

abbrev H (X : SchFT K) := (single X).HD 1

variable (s : ShortWeierstrassModel K)

abbrev A := EC.Chart.A s.ellipticCurve
abbrev incl := EC.Chart.inc s.ellipticCurve
abbrev i := EC.Chart.morph s.ellipticCurve

lemma i_comp : i s ≫ s.ellipticCurve.scheme.π = Sp.map (incl s) :=
  congrArg Scheme.pt.hom (s.ellipticCurve.π_lift (incl s) (EC.Chart.point s.ellipticCurve))

def U : SchFT K where
  X := Sp (A s)
  π := Sp.map (incl s)
  sft := by
    rw [← i_comp]
    constructor

instance : IsAffine (U s).X := inferInstanceAs (IsAffine (Sp (A s)))

def j : U s ⟶ s.ellipticCurve.scheme := ⟨i s, i_comp s⟩

instance : IsOpenImmersion (j s).hom := inferInstanceAs (IsOpenImmersion (i s))

abbrev C := R (U s)
abbrev k := coeff (U s)
def iso : A s ≃+* C s := Sp.global
lemma iso_inc (a : K) : iso s (incl s a) = k s a := (Sp.adj_map ..).symm

def x := iso s (EC.Chart.x s.ellipticCurve)
def y := iso s (EC.Chart.y s.ellipticCurve)
def c : C s := k s s.a
def p : C s := 2 * y s
def q : C s := 3 * x s ^ 2 - c s

abbrev D := diff (U s)
abbrev W := (D s).cdga.Piece 1
abbrev forms (X : SchFT K) := (NΓ K).obj (Opposite.op X)
abbrev clas {X : SchFT K} (w : (forms X).E 1) : H X := X.formsD 1 ((forms X).cl w)
abbrev action : H s.ellipticCurve.scheme →ₗ[K] H (U s) := pullD 1 (singleMap (j s))

/-- The algebraic normalization: restriction to the affine chart is
`ω = dx/(2y)` and `-xω`. We require the representatives to be cycles. -/
def IsNormalizedBasis (d : Basis (Fin 2) K (s.cell.HD 1)) : Prop :=
  ∃ w : W s, (D s).dx₁ (x s) = p s • w ∧ (D s).dx₁ (y s) = q s • w ∧
    (forms (U s)).Cycle (ingo (U s) w) ∧ (forms (U s)).Cycle (ingo (U s) (-(x s • w))) ∧
    action s (d 0) = clas (ingo (U s) w) ∧ action s (d 1) = clas (ingo (U s) (-(x s • w)))

end

open MixedTate.Elliptic in
/-- The actual comparison and Hodge filtration F¹, in suitable frames.
For any lattice giving our curve, the period table appears (up to
conventions: inverse transpose). -/
def EllipticCohomologyCalibration : Prop :=
  ∀ {K : Type} [Field K] (s : ShortWeierstrassModel K) (σ : K →+* ℂ) (L), MatchesLattice s σ L →
    ∀ η, Quasis L η →
      ∃ r : s.cell.Frames σ 1 (Fin 2),
        IsNormalizedBasis s r.d ∧ (∀ d, IsNormalizedBasis s d → d = r.d) ∧
        s.cell.FD 1 1 = K ∙ r.d 0 ∧
        (r.period⁻¹).val = (quasiTable L η)ᵀ

end OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
