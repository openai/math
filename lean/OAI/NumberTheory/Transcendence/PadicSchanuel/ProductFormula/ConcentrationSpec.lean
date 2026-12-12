module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.ApproximationFamilies
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.SplitMeans

/-!
# Concentration of embeddings with prescribed root values

Fix roots of selected coordinates at the center of an approximation family.
The split product-formula law gives a lower bound on the mass of embeddings
that approximate the target tuple and realize a prescribed conjugate of the
selected roots. These embeddings also agree on an algebraic marker that controls
the selected p-adic place on constants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

open Approximation Filter

/-- Concentration of embeddings for root orders bounded by a small power. -/
class PacketConcentration : Prop where
  has {p : ℕ} [Fact p.Prime] {good : Law p → Prop} (hg : Adjustable good)
      {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} (hx : ∀ i, ‖x i‖ ≤ 1)
      {m : ℕ} {idx : Fin m → ι} (S : Family x idx)
      (e : PadicAlgEquiv p) {tc : ℂ} (ht : IsAlgebraic ℚ tc)
      (κ : Type) [Fintype κ] :
    ∀ᶠ n in atTop,
      ∀ (sel : κ → ι) (M : ℕ), M.Coprime p →
        (M : ℝ) ≤ (S.k n : ℝ) ^ (S.ξ / (4 * (Fintype.card ι + Fintype.card κ + 2 : ℝ))) →
        ∀ (r : κ → ℂ_[p]), (∀ j, r j ^ M = S.w n (sel j)) → (∀ j, ‖r j - 1‖ < 1) →
          ∀ (ζ : ℂ_[p]), ζ ^ M = 1 →
            ∃ μ : Law p, good μ ∧
              (∀ i, μ.h (e.symm (S.w n i)) ≤ 1 + (m + 1 + (S.R + 1)) * S.H n) ∧
              ∀ (α : κ → ℕ),
                (∃ g : ℂ_[p] ≃ₐ[ℚ] ℂ_[p], g (e tc) = e tc ∧
                  (∀ i, g (S.w n i) = S.w n i) ∧ (∀ j, g (r j) = r j * g ζ ^ α j)) →
                (S.k n : ℝ) ^ (S.ξ / 2 - 1) ≤ μ.mass
                  {σ | σ tc = e tc ∧
                    (∀ i, dist (σ (e.symm (S.w n i))) (x i) ≤
                      Real.exp (- ((S.k n : ℝ) ^ (1 + 2 * S.ξ)))) ∧
                    ∀ j, ‖σ (e.symm (r j)) / σ (e.symm ζ) ^ α j - 1‖ < 1}

end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula
