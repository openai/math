module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds

/-! # Salary budgeting at all scales -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

variable {σ : Type} [Finite σ]
    (V : Venue (orthant σ))
    {W : Type*} [Norm W]

/-- Family of wages is additive, bounded by the norm at all scales. -/
structure Caps (j : ℕ) (C : ℝ) (f : W → V.C.Obj → ℂ) : Prop where
  isCharge (w) : IsCharge (C := V.C.triCat) (f w)
  funds {y a} : 0 < a → (∀ i, a ≤ y i) →
    ∀ w, V.Funds (ic y) (C * ‖w‖ / a ^ j) (f w)

variable {V} {j : ℕ} {C : ℝ} {f : W → V.C.Obj → ℂ}

lemma Caps.comp {W' : Type*} [Norm W']
    (h : V.Caps j C f) (e : W' → W) (n : ∀ w, ‖e w‖ = ‖w‖) :
    V.Caps j C (fun w => f (e w)) where
  isCharge w := h.isCharge _
  funds ha hy w := by rw [← n w]; exact h.funds ha hy _

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
