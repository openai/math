module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Speed
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff

/-!
# Orbit meters

`Matches` spells out what it means for the numbers of a `PairGauge`
to be the ones obtained from the orbit formula (§C.11). `Meter`
gives matching, existence of the formulas on GL and SU on the required domains,
and positive semidefiniteness.

We write the matrix formulas using *raw matrices* (smoothness test in
the ambient real vector space). No dependence on instances for Lie groups.
`OrbitDensityFormula` uses just the smooth cost density part of the orbit formula,
in matrix tangent coordinates (in SU we use the 12 entry and imaginary part of 11).
These are actual densities (in positive plane coordinates; hence also on
Riemann surfaces in holomorphic coordinates). `Formula` adds velocities and
primitive formulas, extends to C¹, and includes other frame choices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology ComplexConjugate Matrix.Norms.Frobenius
open SurfaceEnergy SurfaceMetric

/-! ## Raw matrix coordinates -/

section Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "F" => Matrix ι ι ℂ

def general : Set F := {g | g.det ≠ 0}

/-- Left derivative. -/
def left (g : ℂ → F) (z : ℂ) : ℂ →L[ℝ] F :=
  (ContinuousLinearMap.mul ℝ F ((g z)⁻¹)).comp (fderiv ℝ g z)

variable [Digit] {A : Arena} {t : Therm}
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def glCoord : F →L[ℝ] F := .id ..

def OrbitDensityFormula (S : Set F) (pr : F →L[ℝ] E)
    (x : ComplexState A t ι) (B : Form (ComplexState A t ι)) (D : Dial E) : Prop :=
  ∀ {s : Set ℂ}, IsOpen s → ∀ (g : ℂ → F),
    ContDiffOn ℝ ∞ g s → Set.MapsTo g s S →
    ∀ᵐ z ∂volume.restrict s,
      B.cost (fun w => x.wire (g w)) z =
        D.bill (pr (left g z 1)) (pr (left g z Complex.I))

structure Formula (S : Set F) (pr : F →L[ℝ] E)
    (x : ComplexState A t ι) (B : Form (ComplexState A t ι)) (D : Dial E) : Prop where
  bill : OrbitDensityFormula S pr x B D
  velocity (g : ℝ → F) (v : F) (h0 : g 0 = 1) (hv : HasDerivAt g v 0)
      (h : ∀ᶠ r in 𝓝 (0 : ℝ), g r ∈ S) :
    Tendsto (fun r => dist (x.wire (g r)) x ^ 2 / r ^ 2) (𝓝[≠] 0) (𝓝 (D.p (pr v) (pr v)))
  density {s : Set ℂ} (hs : IsOpen s) (g : ℂ → F) (hg : ContDiffOn ℝ 1 g s)
      (hm : Set.MapsTo g s S) :
    let f := fun w => x.wire (g w)
    LocallyLipschitzOn s f ∧ ∀ᵐ z ∂volume.restrict s, D.At B f z (pr.comp (left g z))

end Matrix

variable [Digit] {A : Arena} {t : Therm}

/-- Testing a bound on infinitesimal speed in all directions at the identity. -/
def Infinitesimal {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Set (Matrix ι ι ℂ)) (x : ComplexState A t ι) (B : ℝ) : Prop :=
  0 ≤ B ∧
  ∀ (g : ℝ → Matrix ι ι ℂ) (v : Matrix ι ι ℂ), g 0 = 1 → HasDerivAt g v 0 →
    (∀ᶠ s in 𝓝 (0 : ℝ), g s ∈ S) →
      ∃ c ≤ B * ‖v‖, Tendsto (fun s => dist (x.wire (g s)) x / |s|) (𝓝[≠] 0) (𝓝 c)

/-! ## Two wires -/

abbrev Two := Matrix Bool Bool ℂ

/-- Tangents used for `M`. -/
def l (α γ : ℝ) (z : ℂ) : Two :=
  Matrix.of fun
  | false, true => α * z
  | true, false => γ * conj z
  | _, _ => 0

/-- SU(1,1) in coordinates. -/
def special : Set Two := {g |
  g.det = 1 ∧ g true true = conj (g false false) ∧ g true false = conj (g false true)}

def signature : Two := Matrix.diagonal (fun i => if i then -1 else 1)

abbrev SUPlane := ℂ × ℝ

def suCoord : Two →L[ℝ] SUPlane :=
  ({ toFun := fun g => (g false true, (g false false).im)
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => Prod.ext rfl (Complex.smul_im _ _)
    } : Two →ₗ[ℝ] SUPlane).toContinuousLinearMap

def probe (D : Dial Two) (α γ : ℝ) : ℝ :=
  D.bill (l α γ 1) (l α γ Complex.I)

def suProbe (D : Dial SUPlane) : ℝ :=
  D.bill (suCoord (l 1 1 1)) (suCoord (l 1 1 Complex.I))

local notation "N" => ComplexState A t Unit
local notation "Y" => ComplexState A t Bool

def SUCap (x : Y) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ε > (0 : ℝ), ∀ᶠ g in 𝓝 (1 : Two),
    g ∈ special → dist (x.wire g) x ≤ (C + ε) * ‖g - 1‖

def SULip (x : Y) : Prop := ∃ C, SUCap x C

/-! ## Matching -/

/-- The subset of §E9 requirements we use to define the numbers.
A §E9 primitive always gives an `Appraisal`. -/
structure Appraisal {ι : Type} [Finite ι] (B : Form (StateSpace A t ι)) : Prop where
  valid : B.Valid
  symmetry [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) :
    B.MapsTo B (StateSpace.act g)
  limit {k : Kind} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {p : k.Plane → S} {g : ConformalMetric S} (hp : Fleet k p) (hg : Fits k p g)
      {ρ : deck p → Matrix ι ι ℤ} {f : k.Plane → StateSpace A t ι} (hf : StateSpace.House g ρ f) :
    Tendsto (fun n => A.price p (fun z => (f z).rho n)) atTop (𝓝 (B.J p f))

structure PairFormAgreement (P : PairGauge) (a b : N) (B : Form Y) : Prop where
  byGL : OrbitLip (pair a b) →
    ∀ D, OrbitDensityFormula general glCoord (pair a b) B D → ∀ α γ, P.M a b α γ = probe D α γ
  bySU : SULip (pair a b) →
    ∀ D, OrbitDensityFormula special suCoord (pair a b) B D → P.H a b = suProbe D

/-- The numbers recover the cost evaluations (§G.2), for **any**
§E.9 tariff and orbit formulas. Only asks for `M` on GL-Lipschitz pairs
and `H` on SU-Lipschitz pairs (Maxwell entries throughout). No particular
extension elsewhere is required. -/
def Matches (P : PairGauge) : Prop :=
  ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} (a b : ComplexState A t Unit),
    a.Maxwell → b.Maxwell → ∀ B, Appraisal B → PairFormAgreement P a b B

def gauge : PairGauge :=
  letI : Nonempty PairGauge := ⟨⟨fun _ _ _ _ => 0⟩⟩
  Classical.epsilon Matches

/-! ## Laws -/

/-- Domain of `M`: nodes with locally Lipschitz GL orbit. -/
def Edge (a b : N) : Prop :=
  a.Maxwell ∧ b.Maxwell ∧ OrbitLip (pair a b)

/-- Domain of `H`: nodes with locally Lipschitz SU orbit. -/
def Arc (a b : N) : Prop :=
  a.Maxwell ∧ b.Maxwell ∧ SULip (pair a b)

structure Formulas : Prop where
  appraisal {ι : Type} [Finite ι] {B : Form (StateSpace A t ι)} (hB : StateSpace.IsTariff B) : Appraisal B
  canonical (ι : Type) [Finite ι] : Appraisal (StateSpace.tariff A t ι)
  price {ι : Type} [Finite ι] {B : Form (StateSpace A t ι)} (hB : Appraisal B)
      {k : Kind} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {p : k.Plane → S} {g : ConformalMetric S} (hp : Fleet k p) (hg : Fits k p g)
      {ρ : deck p → Matrix ι ι ℤ} {f : k.Plane → StateSpace A t ι} (hf : StateSpace.House g ρ f) :
    B.J p f = StateSpace.price p f
  gl {ι : Type} [Fintype ι] [DecidableEq ι]
    {x : ComplexState A t ι} {B : Form (ComplexState A t ι)} (hx : OrbitLip x) (hB : Appraisal B) :
    ∃ D, Formula general glCoord x B D
  su {x : Y} {B : Form Y} (hx : SULip x) (hB : Appraisal B) :
    ∃ D, Formula special suCoord x B D
  suLip_iff {x : Y} : SULip x ↔ LocallyLipschitzOn special (fun g => x.wire g)
  suCap_of {x : Y} {C : ℝ} (h : OrbitBound x C) : SUCap x C
  arc_of {a b : N} (h : Edge a b) : Arc a b
  orbit_iff {ι : Type} [Fintype ι] [DecidableEq ι] {x : ComplexState A t ι} (hx : OrbitLip x) {C : ℝ} :
    OrbitBound x C ↔ Infinitesimal general x C
  suCap_iff {x : Y} (hx : SULip x) {C : ℝ} : SUCap x C ↔ Infinitesimal special x C

structure MeterAt (P : PairGauge) : Prop where
  psd {a b : N} (h : Edge a b) (α γ : ℝ) : 0 ≤ P.M a b α γ
  quadratic {a b : N} (h : Edge a b) (α γ : ℝ) :
    P.M a b α γ =
      α^2 * P.X a b + γ^2 * P.Y a b + α * γ * (P.H a b - P.X a b - P.Y a b)
  nonneg {a b : N} (h : Arc a b) : 0 ≤ P.H a b
  seminorm {a b : N} (h : Edge a b) :
    Real.sqrt (P.M a b 0 0) = 0 ∧
    ∀ α γ, 0 ≤ Real.sqrt (P.M a b α γ) ∧
      ∀ c : ℝ, Real.sqrt (P.M a b (c * α) (c * γ)) = |c| * Real.sqrt (P.M a b α γ)
  triangle {a b : N} (h : Edge a b) (α γ β δ : ℝ) :
    Real.sqrt (P.M a b (α + β) (γ + δ)) ≤ Real.sqrt (P.M a b α γ) + Real.sqrt (P.M a b β δ)

def Velocity (s : Set Two) (v : Two) : Prop :=
  ∃ g : ℝ → Two, g 0 = 1 ∧ (∀ᶠ t in 𝓝 0, g t ∈ s) ∧ HasDerivAt g v 0

def Test (s : Set Two) (α γ : ℝ) : Prop :=
  Velocity s (l α γ 1) ∧ Velocity s (l α γ Complex.I)

/-- Validation of the gauge used in §G. -/
class Meter : Prop where
  canonical [Digit] : Matches gauge
  formulas [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} :
    Formulas (A := A) (t := t)
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge}
    (hP : Matches P) : MeterAt (A := A) (t := t) P
  special_iff (g : Two) : g ∈ special ↔ g.det = 1 ∧ star g * signature * g = signature
  su_coord : suCoord 1 = 0 ∧ ∃ f : SUPlane → Two, f 0 = 1 ∧
      AnalyticAt ℝ f 0 ∧
      (∀ᶠ z in 𝓝 0, f z ∈ special ∧ suCoord (f z) = z) ∧
      ∀ᶠ g in 𝓝 1, g ∈ special → f (suCoord g) = g
  testGL (α γ : ℝ) : Test general α γ
  testSU : Test special 1 1

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec

/-!
## A cancellation example (§G.2)
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

/-- A scalar illustration for positive semidefinite quadratic forms in general. -/
def Cancellation : Prop :=
  let m : ℝ → ℝ → ℝ := fun α γ => (α - γ) ^ 2
  (∀ α γ, m α γ = α^2 - 2 * α * γ + γ^2) ∧
  (∀ α γ, 0 ≤ m α γ) ∧
  m 1 1 = 0 ∧ m 1 0 = 1 ∧ m 0 1 = 1

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec

/-!
## Flat interpolation (§G.7)
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology ComplexConjugate ENNReal Matrix.Norms.Frobenius

/-- Consequence of homogeneous interpolation on a flat torus. -/
class Flat : Prop where
  graphs (R : ℝ) (hR : 0 < R) : ∃ C > 0,
    ∀ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge},
      Matches P → ∀ {a b : ComplexState A t Unit}, Edge a b →
        a.Interpolates true b R (C * P.X a b) 1 ∧
        b.Interpolates false a R (C * P.Y a b) 1

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
