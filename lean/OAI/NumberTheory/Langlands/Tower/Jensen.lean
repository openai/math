module

public import OAI.NumberTheory.Langlands.Tower.Basic
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.MeanBasic
public import OAI.ArithmeticGeometry.Langlands.Depth

/-!
# Classical two-part Jensen on towers

Our
target can be a single point, since our transfer principle
doesn't require a reverse comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {S : Set (Cp p)} (T : Tower (Cp p) S)

/-- A two-part Jensen mean, with weight η on U; works for all analytic functions.
We test the expectation bound with bounded cost functions to avoid infinite depth. -/
def IsJensen (x : T.X) (U : Set T.X) (η : ℝ) (ν : Mean U) (μ : Mean T.X) : Prop :=
  ∀ f ∈ T.R, ∀ {d : U → ℝ} {e : T.X → ℝ}, HasBound d → HasBound e →
    (∀ u : U, Deep p (f u) (d u)) → (∀ y, Deep p (f y) (e y)) →
    Deep p (f x) (η * ν d + (1 - η) * μ e)

/-- Existence of tight Jensen mean. -/
def HasJensen (x : T.X) (U : Set T.X) (η : ℝ) : Prop :=
  ∃ ν : Mean U, ∃ μ : Mean T.X, μ.Tight ∧ T.IsJensen x U η ν μ

/-- Disc for the cyclotomic variation, DF:03:prob replacement. -/
class JensenDisc : Prop where
  exists_terminal {p : ℕ} [Fact p.Prime] {r r' η : ℝ} {D : ℕ}
      (hr : 0 < r) (hr' : r' ≤ D) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
      (hrη : η * (D + 1) + r < r')
      (T : Tower (Cp p) {z : Cp p | Deep p (z - 1) r})
      (x : T.X) (hx : Deep p (T.proj x - 1) r') :
      ∃ U : Set T.X, IsCompact U ∧ (∀ u ∈ U, Depth p (T.proj u - 1) D) ∧ T.HasJensen x U η

end OAI.NumberTheory.Langlands.Tower
