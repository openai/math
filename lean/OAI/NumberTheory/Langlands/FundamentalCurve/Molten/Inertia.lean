module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Pulse
public import OAI.NumberTheory.Langlands.ArtinWitness

/-!
# Inertia

Paper 2 `fc:M:inertia`. The stabilizer at the Artin level and
the splitting test on any tape backing that level.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections

variable (B : Base) (F : GField) (p : Nat.Primes) (e : B.P.Eval p)

structure Inertia : Prop where
  pulse : Pulse (tangent (B.artin F) p e) p
  /-- All slices. -/
  formula (j : ℤ) (g : F.G) :
    let v := B.sector p e F
    g ∈ slice (tangent (B.artin F) p e) p j ↔
    (v.arFrob ℚ ^ j)⁻¹ * g ∈ v.inertia ℚ
  /-- Splitting on any positive window means right-invariance by inertia. -/
  split {L : ℝ} {t : Tape B.P L} {l : t.Label F.G} :
    l.Phase (B.artin F) → t.Full → p ∈ t.uses →
    ∀ A w {a b}, a < b → ∀ s,
      Split l e A w a b s ↔
      ∀ k ∈ (B.sector p e F).inertia ℚ, ∀ g, g ∈ s ↔ g * k ∈ s

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
