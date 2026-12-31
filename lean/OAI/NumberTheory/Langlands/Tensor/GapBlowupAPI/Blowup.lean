module

public import OAI.NumberTheory.Langlands.Tensor.Law

/-! # Limits of blown-up gaps -/

public section

namespace OAI.NumberTheory.Langlands.Tensor

open Filter Topology

/-- At a fixed nonarchimedean tariff, if we can magnify the gaps coefficient
by coefficient, the result comes from a price at trivial tariff (on a
residue field). -/
class GapBlowupAPI : Prop where
  gap_blowup : ∀ {K} [Field K] {X ι : Type} {τ : Tariff K}
      (p : ι → Price X K), (∀ i, (p i).Law τ) → τ.side = 0 →
      ∀ {c : ι → ℝ} {l : Filter ι} [NeBot l], Tendsto c l atTop →
      ∀ (d : X → X → ℝ),
      (∀ x y, Tendsto (fun i => c i * (p i).gap τ x y) l (𝓝 (d x y))) →
      ∃ L : Type, ∃ _ : Field L, ∃ q : Price X L,
        q.Law .trivial ∧ ∀ x y, q.gap .trivial x y = d x y

end OAI.NumberTheory.Langlands.Tensor
