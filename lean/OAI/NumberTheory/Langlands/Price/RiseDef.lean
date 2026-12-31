module

public import OAI.NumberTheory.Langlands.DelayDef

/-!
# Vertical rise bounds
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology

variable {C : TriCat.{0}}

/-- Vertical rise estimates on price families, towards zero from the right. -/
structure Rise (P : ℝ → Price C) (K : ℝ) : Prop where
  K_nonneg : 0 ≤ K
  mono ⦃s t : ℝ⦄ : 0 < s → s ≤ t → ∀ X, (P s).mass X ≤ (P t).mass X
  charge ⦃s t : ℝ⦄ : 0 < s → s ≤ t → ∀ X,
    ‖(P t).Z X - (P s).Z X‖ ≤
      K * Real.sqrt ((P t).mass X * ((P t).mass X - (P s).mass X))
  test ⦃s t : ℝ⦄ : 0 < s → s ≤ t → ∀ p X,
    |(P t).r p X - (P s).r p X| ≤
      K * Real.sqrt ((P t).mass X * ((P t).mass X - (P s).mass X))
  speed ⦃s t u : ℝ⦄ : 0 < s → s ≤ t → t ≤ u → ∀ X,
    (u-s)*((P t).mass X - (P s).mass X) ≤ K*(t-s)*(P u).mass X

noncomputable def bank (P : ℝ → Price C) (B : Price C) (K : ℝ) : DelayData C where
  base := B
  K := K
  mass X := limUnder (𝓝[>] 0) (fun t => (P t).mass X)
  Z X := limUnder (𝓝[>] 0) (fun t => (P t).Z X)
  r p X := limUnder (𝓝[>] 0) (fun t => (P t).r p X)

end OAI.NumberTheory.Langlands.Price
