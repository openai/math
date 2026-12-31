module

public import OAI.NumberTheory.Langlands.Law.Ladder
public import OAI.NumberTheory.Langlands.NeutralSeed

import OAI.NumberTheory.Langlands.Law.Branch.Selector
import OAI.NumberTheory.Langlands.NeutralSeed.NeutralSeedBound

/-! P4 binary tree theorem. -/

public section
namespace OAI.NumberTheory.Langlands.Law

open Real

instance treeAPI : TreeAPI := by
  exact Branch.tree Branch.selector

instance ladderAPI : LadderAPI := by
  exact ladder_of_tree

/-- P4 `neutral:tree`. Take `ι := Fin q`. -/
theorem binary_tree (c : ℝ) (hc : 0 < c) (ι : Type) [Fintype ι] :
    ∃ C : ℝ, ∀ {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
      [QLinear A] {d₀}, NeutralSeed A c d₀ →
      ∀ {d : ℕ} {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {x : (Fin d → Bool) → Probe A ι}, IsTree δ Probe.value x →
        log (2 + d) ≤ C * treeBound δ := by
  obtain ⟨B,h⟩ := NeutralSeed.toSeedEventually.{0} c hc
  obtain ⟨C,g⟩ := Branch.bound_original Branch.selector B ι
  exact ⟨C, fun s => g (h _ _ s)⟩

/-- In fact we can omit loglog. -/
theorem binary_tree_strong (c : ℝ) (hc : 0 < c) (ι : Type) [Fintype ι] :
    ∃ C : ℝ, ∀ {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
      [QLinear A] {d₀}, NeutralSeed A c d₀ →
      ∀ {d : ℕ} {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {x : (Fin d → Bool) → Probe A ι}, IsTree δ Probe.value x →
        log (2 + d) ≤ C * ((δ^2)⁻¹ * log (2/δ)) := by
  obtain ⟨B,h⟩ := NeutralSeed.toSeedEventually.{0} c hc
  obtain ⟨C,g⟩ := Branch.bound Branch.selector B ι
  exact ⟨C, fun s => g (h _ _ s)⟩

end OAI.NumberTheory.Langlands.Law
