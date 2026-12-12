module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.TwoStageEncoding
public import OAI.RingTheory.TruncatedJet
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.PolynomialDenominators

/-!
# An encoding with prescribed jet values

The input polynomials prescribe the values of polylogarithm lifts at the two
selected endpoints. The auxiliary definition compares jets of torus polynomials
with the jets of the lifts in the relevant degrees. A single multiplier jet
serves all the input polynomials.
-/

@[expose] public noncomputable section

open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding

open Filter Polylogarithm Calibration

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet c z t tc L}

variable {h : ℕ} {sel : Fin h → Fin n}

abbrev JetPolynomial (n : ℕ) := MvPolynomial (Option (Coord n)) ℚ

/-- Payloads: expressions to transmit as jets. -/
abbrev JetPolynomials (d : PolylogEncodingShape h sel) := d.O → d.shape.In → JetPolynomial n

/-- JetPolynomials costs:
* prefix slots: subpower degree and log length, integral;
* extra slots: bigger budget and denominator D allowed. -/
abbrev JetPolynomialBounds (c : GrowthScale I) (D : I → ℕ) (extra : Bool) (f : I → JetPolynomial n) :=
  RankEstimates.BoundedDenominatorFamily c (if extra then 1 - c.a / 2 else 0) (if extra then D else 1) f

def JetPolynomialFamilyBounds (B : Calibration.Base P) (d : PolylogEncodingShape P.h P.sel) (F : I → JetPolynomials d) : Prop :=
  ∀ o r, JetPolynomialBounds c B.D (d.extra r) (fun i => F i o r)

local notation "τ" => tatePeriod

def jetPolynomialCoordinates : Option (Coord n) → ThetaLimit n := (·.elim .t ThetaLimit.x)

def readout (R : ℕ) (q : ThetaLimit n → ℂ) :
    JetPolynomial n →ₐ[ℚ] Jet (ThetaLimit n) (R-1) ℂ :=
  MvPolynomial.aeval (Jet.expCoordinate (R-1) τ q ∘ jetPolynomialCoordinates)

def commonMultiplierJet (R : ℕ) (q : ThetaLimit n → ℂ) : Jet (ThetaLimit n) (R-1) ℂ :=
  R.factorial * Jet.expCoordinate (R-1) τ q .u * Jet.expCoordinate (R-1) τ q .j ^ R

/-- Desired lift through degrees below level r (only those matter). -/
def target (R r : ℕ) (q : ThetaLimit n → ℂ) (f : JetPolynomial n) : Jet (ThetaLimit n) (R-1) ℂ :=
  (τ⁻¹ ^ r) • (commonMultiplierJet R q * readout R q f)

/-- JetErrorBound at one endpoint. -/
structure JetErrorBound (k a s : ℝ) (d : PolylogEncodingShape h sel) (L : d.shape.Lifts ℂ)
    (q : ThetaLimit n → ℂ) (arc : Bool) (F : JetPolynomials d) : Prop where
  multiplier_coeff_le (m) : ‖Jet.coeff m (commonMultiplierJet d.R q)‖ ≤ 1
  multiplier_constant_norm_ge : Real.exp (-(3 * k ^ s)) ≤ ‖Jet.constant (commonMultiplierJet d.R q)‖
  small (o r m) : ‖(L o r).coeff m‖ ≤ Real.exp (-(k ^ s / 4))
  error (o r) (m : ThetaLimit n →₀ ℕ) (h : m.degree < d.shape.level r) :
    ‖(L o r).coeff m - (if d.extra r ≤ arc then
      Jet.coeff m (target d.R (d.shape.level r) q (F o r)) else 0)‖ ≤
      Real.exp (-(k ^ (1 + a / 16)))

def RealizesPolynomials {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel} (g : TwoStageEncoding B d)
    (F : I → JetPolynomials d) : Prop :=
  ∀ᶠ i in c.U, ∀ s ∈ c.interval, ∀ σ u y,
    let X := g.preset.torusCenters i σ u y
    X.RegularSplit (c.k i) c.a s → ∀ arc,
      JetErrorBound (c.k i) c.a s d
        (d.shape.lifts (g.code i arc) (X.ℓ arc true arc))
        (X.q arc true arc) arc (F i)

/-- Assembly node. -/
def JetRealization : Prop :=
  ∀ {I : Type} {p n L : ℕ} [Fact p.Prime]
    {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet c z t tc L}
    (B : Calibration.Base P) (d : PolylogEncodingShape P.h P.sel) (F : I → JetPolynomials d),
    JetPolynomialFamilyBounds B d F → ∃ g : TwoStageEncoding B d, RealizesPolynomials g F

end OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding
