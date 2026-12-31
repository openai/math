module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Far

/-!
# Local geometry for separating and calibrating

Geometry-only assertions (without operators) needed for the intersection
formula `fc:topos:contact` and in `fc:topos:calibration`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open Filter Topology TimeGroup
open scoped ENNReal

variable (G : Ground)

/-- Points with a contact in `S`. -/
def incidence (x y : G.Z) (S : Set G.Z) : Set G.Pt :=
  {χ | ∃ d : G.Z, d • χ = χ ∧ x * d / y ∈ S}

/-- Intersection pattern in `fc:topos:contact`. -/
structure Restriction (x y : G.Z) (b : Pattern G.Z) (c : Pattern G.Pt) : Prop where
  carrier : c.carrier = G.incidence x y b.carrier
  height (χ) : ENNReal.ofReal (c χ) = G.D b x y χ

variable [G.Places]

/-- Basic orbit geometry. -/
class OrbitRules : Prop where
  t2 : T2Space G.Pt
  second : SecondCountableTopology G.Pt
  continuous : ContinuousSMul G.Z G.Pt
  surjective : Function.Surjective G.place
  compact (v) : IsCompact (G.place ⁻¹' {v})
  open_fiber (v) : IsOpen (G.place ⁻¹' {v})
  place_eq (χ ψ) : G.place χ = G.place ψ ↔ ∃ z : G.Z, z • χ = ψ
  time_finite (χ p) : G.place χ = some p → ∀ t : ℝ,
    (∃ z : G.Z, z • χ = χ ∧ z.1.toAdd = t) ↔ ∃ n : ℤ, t = n * Real.log p.val
  time_infinite (χ) : G.place χ = none → ∀ t : ℝ, ∃ z : G.Z, z • χ = χ ∧ z.1.toAdd = t
  separates (z : G.Z) : (∀ χ : G.Pt, z • χ = χ) → z.1.toAdd = 0 → z = 1

/-- Rules for intersections. -/
class IntersectionRules : Prop where
  finite {b : Pattern G.Z} {x y} :
    x / y ∉ b.carrier → ∀ χ, G.D b x y χ ≠ ∞
  zero {b : Pattern G.Z} {x y χ} :
    χ ∉ G.incidence x y b.carrier → G.D b x y χ = 0
  lower (x y) {b : Pattern G.Z} :
    Continuous b.height → LowerSemicontinuous (G.D b x y)
  restrict {b : Pattern G.Z} {x y} :
    x / y ∉ b.carrier → ∃ c, G.Restriction x y b c
  continuous {b : Pattern G.Z} {x y c} :
    x / y ∉ b.carrier → G.Restriction x y b c → Continuous b.height → Continuous c.height
  margin {b U : Pattern G.Z} {x y χ} :
    b.Envelope U → x / y ∉ b.carrier → χ ∈ G.incidence x y b.carrier →
    G.D b x y χ < G.D U x y χ
  cofinal {b : Pattern G.Z} {x y c} {U} :
    x / y ∉ b.carrier → G.Restriction x y b c → c.Envelope U →
      ∃ F, b.Envelope F ∧ x / y ∉ F.carrier ∧
        ∀ χ ∈ G.incidence x y F.carrier,
          G.D F x y χ < ENNReal.ofReal (U χ)
  orbit (v) (r : ℝ) : 0 ≤ r →
    ∃ b : Pattern G.Z, 1 ∉ b.carrier ∧
      G.incidence 1 1 b.carrier = G.place ⁻¹' {v} ∧
      ∀ χ, G.place χ = v → G.D b 1 1 χ = ENNReal.ofReal r

/-- Geometry for calibration (`fc:topos:scale`). -/
class CalibrationRules : Prop where
  far {F : Pattern G.Z} (h : Continuous F.height) (a : G.Z) :
    Tendsto (fun f : G.Far =>
        G.D F (a / f.jump) 1 f.pt / ENNReal.ofReal (f.duration a))
      (comap Far.prime cofinite) (𝓝 (ENNReal.ofReal (F a)))
  calibrate (φ : ℝ → ℝ) :
    Continuous φ → (∀ x, 0 ≤ φ x) → tsupport φ ⊆ Set.Ioo 1 2 →
    (∫ x, φ x) = 1 →
      ∃ F : ℝ → Pattern G.Z,
        (∀ t, 0 < t → (F t).IsCutoff ∧ 1 ∉ (F t).carrier ∧
          ∀ z, F t z = φ (Real.log (scale z) / t) / t) ∧
        ∀ χ, Tendsto (fun t => G.D (F t) 1 1 χ) atTop (𝓝 1)

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
