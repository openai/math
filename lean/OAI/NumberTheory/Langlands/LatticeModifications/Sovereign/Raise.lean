module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit

/-!
# Raising the floor

Increasing the threshold if needed. Like `Reservoir.raise`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sovereign

open Wall

variable (b : Sovereign)

def raise (μ : Threshold) : Sovereign where
  min S := max (b.min S) (μ S)
  accept {_ _ _ _ _ _ _ t _} σ := b.accept σ ∧ μ t.air.shape ≤ t.D.floor

variable {b}

lemma Every.raise {P} (h : b.Every @P) (μ : Threshold) : (b.raise μ).Every @P :=
  fun a => h a.1

lemma Reigns.raise (h : b.Reigns) (μ : Threshold) : (b.raise μ).Reigns where
  issue t _ hΩ _ a v hi d := by
    obtain ⟨σ,hσ⟩ := h.issue t hΩ a v (le_of_max_le_left hi) d
    exact ⟨σ,hσ,le_of_max_le_right hi⟩
  sound a := h.sound a.1
  high a := max_le (h.high a.1) a.2

end OAI.NumberTheory.Langlands.LatticeModifications.Sovereign
