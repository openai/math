module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Trace
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-! Integral good models outside finitely many primes. -/

public section

open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.EC

lemma eventually_gives (E : EC ℚ) :
    ∀ᶠ q : Nat.Primes in cofinite, ∃ M : EC ℤ_[q], M.Gives E := by
  have ha (x : ℚ) : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
  have h (x : ℚ) : ∀ᶠ q : Nat.Primes in cofinite, ‖algebraMap ℚ ℚ_[q] x‖ ≤ 1 :=
    (primes_eventually_padic_le_one (ha x)).mono fun _ h => h _
  filter_upwards [primes_eventually_norm_eq_one (ha E.Δ) E.isUnit_Δ.ne_zero,
    h E.a₁, h E.a₂, h E.a₃, h E.a₄, h E.a₆] with q hΔ h1 h2 h3 h4 h6
  let W : WeierstrassCurve ℤ_[q] := ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h6⟩⟩
  have he : W.map (algebraMap ℤ_[q] ℚ_[q]) =
      E.toWeierstrassCurve.map (algebraMap ℚ ℚ_[q]) := rfl
  have : W.IsElliptic := by
    refine ⟨PadicInt.isUnit_iff.mpr (show ‖algebraMap ℤ_[q] ℚ_[q] W.Δ‖ = 1 from ?_)⟩
    rw [← WeierstrassCurve.map_Δ, he, WeierstrassCurve.map_Δ]
    exact hΔ _ _
  exact ⟨⟨W⟩, coe_injective he⟩

end OAI.NumberTheory.Transcendence.Modularity.EC
