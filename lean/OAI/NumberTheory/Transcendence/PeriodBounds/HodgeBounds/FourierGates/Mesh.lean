module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two-scale mesh (*Arithmetic estimates* end of §12.2)

A positive scalar `R` in these files is the signal unit expressed
in the given cloud's own metric: if this is not the paper's "raw"
unit, scale R and t together. t charges log absolute value.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open Filter Topology

def Round (x : ℝ) (n : ℕ) : Prop :=
  x ≤ n ∧ (∃ j : ℕ, n = 2 ^ j) ∧
  ∀ j : ℕ, x ≤ (↑(2 ^ j : ℕ) : ℝ) → n ≤ 2 ^ j

/-- Loose mesh inequalities, including their consequence on P. -/
structure Mesh (k S R H θ t : ℝ) (P m : ℕ) : Prop where
  lowerN : H * R / (t * S) ≤ (P * (m : ℝ))
  upperN : (P * (m : ℝ)) ≤ 2 * (H * R / (t * S))
  lower : θ * R / (t * k) ≤ m
  upper : (m : ℝ) ≤ 2 * (θ * R / (t * k))
  small : H * k / (2 * θ * S) ≤ P
  large : (P : ℝ) ≤ 2 * H * k / (θ * S)

/-- Also exact rounding on both counts, and P even. -/
structure Pick (k S R H θ t : ℝ) (P m : ℕ) : Prop extends Mesh k S R H θ t P m where
  roundN : Round (H * R / (t * S)) (P * m)
  round : Round (θ * R / (t * k)) m
  even : Even P

/-- Counts at both scales. The `K₀` threshold (eventually in k)
is uniform even in the signal R; the last threshold, for t, can
depend on everything. M lets us force large P. -/
def MeshClaim : Prop :=
  ∀ H θ b M : ℝ, 0 < H → 0 < θ → b < 1 →
  ∀ᶠ k : ℝ in atTop, ∀ β ≤ b, ∀ R > 0,
  ((∀ᶠ t in 𝓝[>] (0 : ℝ),
    ∃ P m : ℕ, M ≤ (P : ℝ) ∧ Pick k (k ^ β) R H θ t P m) ∧
  (∀ (ι : Type) (u : Ultrafilter ι) (t : ι → ℝ),
    Tendsto t u (𝓝[>] 0) →
    ∃ (P : ℕ) (m : ι → ℕ), NeZero P ∧ (∀ i, NeZero (m i)) ∧
      M ≤ (P : ℝ) ∧ ∀ᶠ i in u, Pick k (k ^ β) R H θ (t i) P (m i)))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
