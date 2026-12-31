module

public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.MeanBasic
public import OAI.ArithmeticGeometry.Langlands.Depth

/-!
# Means near Gauss points

Interface to the outer-measure trick for classical Jensen probabilities.
See Tower.Jensen.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

open ArithmeticGeometry.Langlands

/-- Input for classical Jensen on towers. -/
class GaussResults : Prop where
  /-- Ballast Cantor distribution. -/
  cantor {p : ℕ} [Fact p.Prime] (c : Cp p) (D : ℕ) :
    ∃ K : Set (Cp p), IsCompact K ∧ (∀ z ∈ K, Depth p (z - c) D) ∧
      ∃ ν : Mean K, ∀ a : Cp p, ∀ {d : K → ℝ}, HasBound d →
        (∀ z : K, Deep p ((z : Cp p) - a) (d z)) → ν d ≤ D + 1
  /-- Realize a Gauss-node comparison by tight means in a collar. -/
  collar {p : ℕ} [Fact p.Prime] (c : Cp p) (r : ℚ) {l u : ℝ} (hl : l < r) (hu : (r : ℝ) < u) :
    let K := {z : Cp p | Deep p (z - c) l ∧ Shallow p (z - c) u}
    ∃ ν : Mean K, ν.Tight ∧
      (∀ a : Cp p, ∀ {d : K → ℝ}, HasBound d →
        (∀ z : K, Deep p ((z : Cp p) - a) (d z)) → ν d ≤ r ∧ Deep p (c - a) (ν d)) ∧
      (∀ {d : K → ℝ}, HasBound d →
        (∀ z : K, Deep p ((z : Cp p) - c)⁻¹ (d z)) → ν d ≤ -(r : ℝ))

end OAI.NumberTheory.Langlands.Tower
