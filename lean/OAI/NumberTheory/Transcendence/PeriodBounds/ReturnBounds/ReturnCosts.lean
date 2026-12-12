module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Returns

/-!
# From generic degree to return prices (interface)

This builds on the proof of the return bounds.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MarkedSystems

structure RawCost (C H r : ℝ) (d : ℕ) (h δ : ℝ) : Prop where
  price : 1 ≤ H
  height : 1 + h ≤ C * H
  mass : 1 / δ ≤ d * (C * r⁻¹)

def ReturnCostBounds : Prop :=
  ∀ (ι σ : Type) [Fintype ι] [Fintype σ] (idx : σ → ι),
    ∀ (W : Hall) (g : ι → W.A), Generates W g →
    ∀ (H : Hall) (w : Hom H W), w.ψ.Etale →
    ∀ (τ : Type) [Fintype τ] (h : τ → H.A),
      ∃ B > (0 : ℝ), ∀ C p : ℝ, 1 ≤ C → 1 ≤ p →
        ∀ (e : Equations idx), e.Costs C →
        ∀ (Z Y : Hall) (f : Hom Z W) (u : Hom Y H) (b : Hom Y Z),
          BaseComponent g e f → Corner w f u b →
          (Module.finrank ℚ Y.E : ℝ) ≤ p →
          ∀ D : Disk Y σ, D.On (b.ψ ∘ f.ψ ∘ g ∘ idx) →
            ∀ M r : ℝ, 0 < r → Prescribed D.ball M r →
              Offers Y D.ball D.pt (u.ψ ∘ h) (RawCost (B * C * p) M r)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
