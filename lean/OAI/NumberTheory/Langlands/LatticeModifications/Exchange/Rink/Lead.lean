module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Numerical scaling conditions for Exchange

Mixed total cost `B` and exceptional correction `G`, per unit offset
area. Their leading homogeneous parts are the unary counterparts
`P` and `R` times a contact factor `κ`. Furthermore the correction,
even at lower orders, has vanishing of order `m` in its fee variable.
We package just the continuous scaling conditions we will need;
`W` represents width parameters.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

variable {W : Type*} [TopologicalSpace W] [SMul ℝ W]

def Lead (d : ℕ) (κ : ℝ) (P B : W → ℝ) : Prop :=
  ∃ b : ℝ → W → ℝ, Continuous (fun p : ℝ × W => b p.1 p.2) ∧
    (∀ u, 0 < u → ∀ x, u ^ d * B (u⁻¹ • x) = b u x) ∧
    ∀ x, b 0 x = κ * P x

def ExcLead (d m : ℕ) (κ : ℝ) (R G : W → ℝ → ℝ) : Prop :=
  ∃ g : ℝ → W → ℝ → ℝ, Continuous (fun p : ℝ × W × ℝ => g p.1 p.2.1 p.2.2) ∧
    (∀ u, 0 < u → ∀ x z, u ^ d * G (u⁻¹ • x) (u⁻¹ * z) = z ^ m * g u x z) ∧
    ∀ x z, z ^ m * g 0 x z = κ * R x z

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink
