module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PackKit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.HeightPack

/-!
# Interface for angular heights theorem
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open Real Filter

/-- Valid calibrated stage at the specified threshold. -/
structure Stage.Available {M : Mission} (L : Stage M) (threshold P : ℝ) : Prop
    extends L.Valid P where
  sampling : L.F.Sampling
  eq : L.threshold = threshold

/-- Supply of stages on a mission. Existence, not a compatibility
condition: different stages may be realized on different surfaces. -/
structure Mission.Supply (M : Mission) : Prop where
  good : {p | ¬ M.good p}.Finite
  mesh : ∀ (threshold P : ℝ), 1 ≤ P →
    ∃ L : Stage M, L.Available threshold P ∧ L.Mesh P
  deep : ∀ threshold, ∃ k : ℕ, 0 < k ∧ ∀ᶠ T : ℝ in atTop,
    ∃ L : Stage M, L.Available threshold (exp (3*T)) ∧ L.DeepKit k T
  pack : ∀ threshold, ∃ k : ℕ, 0 < k ∧ ∀ᶠ T : ℝ in atTop,
    ∃ L : Stage M, L.Available threshold (exp (3*T)) ∧ L.Mesh (exp (3*T)) ∧ L.PackKit k T

/-- Traces of the representation give the mission traces at powers. -/
def Mission.Traces {K : Type} [Group K] [TopologicalSpace K]
    (M : Mission) (τ : URep K) (h : Nat.Primes → K) : Prop :=
  ∀ p : Nat.Primes, M.good p → ∀ j : ℕ, 0 < j →
    (M.trace p j : ℂ) = τ.char (h p ^ j)

/-- Heights theorem, version used for reciprocity. -/
def Heights : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K]
    (M : Mission) (τ : URep K) (h : Nat.Primes → K),
    M.Supply → M.Traces τ h → Nonempty (HeightPack τ M.d M.good h)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
