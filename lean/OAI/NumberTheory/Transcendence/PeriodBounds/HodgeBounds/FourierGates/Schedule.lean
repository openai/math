module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WindowSchedule

/-!
# Patching prescriptions

Simple supporting facts for the arithmetic test construction.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open VolumeComparison Filter

structure Schedule : Prop where
  availability {H θ βmax : ℝ} :
    0 < H → 0 < θ → βmax < 1 →
    ∀ᶠ k in atTop, ∀ β ≤ βmax, ∀ R > 0,
      ∃ w : Calendar, w.Due k (k ^ β) R H θ
  patch (w : Calendar) (k S R H θ : ℝ) :
    w.Due k S R H θ →
      (∃ s : Set ℕ+, s.Finite ∧ ∀ᶠ b in atTop, w.window b ∈ s) ∧
      (∀ p, (w.board p).Speed) ∧
      (∀ F : ℕ+ → ℕ → Prop, (∀ p, ∀ᶠ b in atTop, F p b) →
        ∀ᶠ b in atTop, F (w.window b) b) ∧
      (∀ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop →
        ∃ p : ℕ+, (∀ᶠ b in u, w.window b = p) ∧
          (w.board p).Fits k S R H θ u tick)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
