module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ArithmeticData

/-!
# Bit match costs

Statements using the unnormalized crossings of `Schanuel.ThermalPrice`;
cf. `Braid` there for simultaneous matches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical Matrix

variable {K : Type} [Field K]

/-- Local cost per crossing. We follow Coin in not normalizing the
crossing by a factor 1/2. -/
def cost (t g : ℝ) (v : RPlace) : ℝ :=
  g * Real.log 2 + (if v = none then t/2 * Real.log 2 else 0)
    + (if v = dyadic then
        -t * Real.log 2 + g * Real.log (Real.cosh (t * Real.log 2 / g))
       else 0)

namespace Zap

variable (K)

def sign (u : Bool × Bool) : K := if u.1 && u.2 then -1 else 1
def phase (u : (Bool × Bool) × Bool) : K := sign K (u.1.1, u.2) * sign K (u.1.2, u.2)

/-- For pairs of endpoint bits at gap g: bounds for inserting middle bits.
X : input format, I : pair indices.
L : input layout; alternative L' recoverable via exchanging bits.
K : field; can plug in base field, nonarchimedean completion field, etc.
g>0. -/
structure MatchRates : Prop where
  rates {K X I : Type} [Field K] [Fintype X] [Nonempty X] [Fintype I] (L L' : Layout Plane X)
      (g : ℝ) (hg : 0 < g)
      (p q : I → Plane) (h : ∀ i, dist (p i) (q i) = g)
      (bits : I → X → Bool × Bool)
      (loc : ∀ i, L.Local (Layout.wire (p i) (q i) Bool) (bits i))
      (exit : ∀ s x y, L.rel s x y →
        (∀ i, q i = s → (bits i x).1 = (bits i y).1) →
        (∀ i, p i = s → (bits i x).2 = (bits i y).2) → L'.rel s x y) :
    let n : ℝ := Fintype.card I
    let V := L.prod (Layout.pi fun i => Layout.atom (midpoint ℝ (p i) (q i)) Bool)
    let f (z : X × (I → Bool)) := ∏ i, phase K (bits i z.1,z.2 i)
    let J := Matrix.of fun z j => f z * (if z.1 = j then 1 else 0)
    let y (x : X → K) z := x z.1 * f z
    -- cost of J:
    (∀ B : ConicProfile K, B.ρ (V.prod L) (vec J) ≤ 2 ^ (n*g)) ∧
    -- archimedean gain, exactly:
    (∀ (σ : K →+* ℂ) (u : X → ℂ),
        eu ((J.map σ) *ᵥ u) ^ 2 = (2^(n/2))^2 * eu u ^ 2) ∧
    ∀ (x : X → K), x ≠ 0 →
      -- recovery:
      (∀ B : ConicProfile K, B.log L' x ≤ B.log V (y x) + n * (g * Real.log 2)) ∧
      -- nonarchimedean:
      (∀ [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K] (v : RPlace) (t : ℝ) (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t),
        v ≠ none → (v = dyadic → OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (2 : K) = (2:ℝ)⁻¹) →
        P.log V (y x) ≤ n * cost t g v + P.log L x)
  soft (t e g : ℝ) (hg : 0 < g) :
    1 + ((Real.exp (-e))^t)^(g/2)⁻¹ =
      Real.exp ((g * Real.log 2 + (-t*e + g * Real.log (Real.cosh (t*e/g)))) / 2) ^ (g/2)⁻¹

end Zap

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison
