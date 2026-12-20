module

public import OAI.NumberTheory.ShaAV.Analytic.Defs

/-!
# Transport of series summation by an isometry
-/

public section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries

variable {w w' : World} {ι : Type*}

/-- If a power series sums to a given value, the same holds after applying
an isometry of worlds to all coefficients, the inputs and the value. -/
lemma Sums.map {F : MvPowerSeries ι ℂ} {x : ι → ℂ} {y : ℂ}
    (h : w.Sums F x y)
    (g : ℂ →+* ℂ) (hg : ∀ z, w'.v (g z) = w.v z) :
    w'.Sums (MvPowerSeries.map g F) (g ∘ x) (g y) := by
  intro ε hε
  obtain ⟨s, hs⟩ := h ε hε
  refine ⟨s, fun t ht => ?_⟩
  have := hs t ht
  rw [← hg] at this
  simpa only [map_sub, map_sum, map_mul, Finsupp.prod, map_prod, map_pow,
    Function.comp_apply, coeff_map] using this

end OAI.NumberTheory.RankCircuits.EC.World
