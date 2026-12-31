module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Covariance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.ContactRules

/-! Geometry inputs for deriving the intersection rules. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open Filter Topology

variable (G : Ground)

/-- Vague continuity of contact measures off the identity. -/
class Vague : Prop where
  duration {a : Pattern G.Z} :
    Continuous a.height → 1 ∉ a.carrier → Continuous (G.duration a)

/-- As primes escape, the time zero stabilizers tend to one. -/
class Shrinking [G.Places] : Prop where
  tendsto {s} (hs : s ∈ 𝓝 (1 : G.Z)) :
    ∀ᶠ p in cofinite, ∀ χ, G.place χ = some p →
      ∀ d : G.Z, d • χ = χ → d.1.toAdd = 0 → d ∈ s

/-- No stabilizer collisions at positive times between different orbits. -/
class Separated [G.Places] : Prop where
  eq {χ ψ : G.Pt} {d : G.Z} :
    0 < d.1.toAdd → d • χ = χ → d • ψ = ψ → G.place χ = G.place ψ

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
