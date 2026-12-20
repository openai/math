module
public import OAI.NumberTheory.RankCircuits.Square.HPrime
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

/-- Parameters on a finest HX scale `G`. Asymptotic degree laws at `h`,
rebates at `r`. -/
structure Roof (G : Scale) where
  h : Scale
  r : Scale
  gaps : ⊥ < r ∧ r < h ∧ h < G
  bar : ℝˢ
  bar_bounds : 0 < bar ∧ r.Mod bar
  primes : HFinset hPrimes
  [small : r.Light primes]
  pays : HFinset hPrimes
  only {p} : p ∈ pays → p ∈ primes

namespace Roof

attribute [instance] small

variable {G : Scale} (t : Roof G)

attribute [trop_trigger bar] bar_bounds

/-- Trigger the gap facts from the occurrence of `t.r.v`. -/
@[trop_trigger Scale.v] theorem gaps_r :
    1 ≺ t.r.v ∧ 1 ≺ₐ[t.r.v] t.h.v ∧ 1 ≺ₐ[t.h.v] G.v := by rtrop [t.gaps]

/-- Trigger the gap facts from `t.h.v`. -/
@[trop_trigger Scale.v] theorem gaps_h :
    1 ≺ₐ[t.h.v] G.v ∧ 1 ≺ₐ[t.r.v] t.h.v ∧ 1 ≺ t.r.v := by rtrop [t.gaps]


instance primes_light : G.Light t.primes :=
  ⟨by rtrop [t.r.light_mod t.primes]⟩

theorem pays_subset : t.pays ⊆ t.primes := fun _ => t.only

instance pays_small : t.r.Light t.pays := Scale.light_of_subset t.pays_subset
instance pays_light : G.Light t.pays := Scale.light_of_subset t.pays_subset

end Roof
end OAI.NumberTheory.RankCircuits.Square
