module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Returns

/-!
# Slowing the scale

Reading the fine gap after changing the scale. We give it
for roots throughout the disk, and for values anywhere
over the disk in the root cover; either assertion even has
uniformity allowing all polynomials (and equations)
up to the given cutoff.

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Filter _root_.Topology

structure Retimed (K k : Stage) (lam : ℝ) : Prop where
  eq (n) : k.k n = decimate (K.k n) lam
  stable (f : ℕ → ℝ) : k.Little f ↔ K.Little f
  lower (t : ℝ) (ht : t < lam) :
    Tendsto (fun n => K.k n ^ t / k.k n) atTop (𝓝 0)
  upper : Tendsto (fun n => K.k n / k.k n) atTop atTop
  fast (f : ℕ → ℝ) (hf : K.Faint f) (C : ℝ) :
    ∀ᶠ n in atTop, ‖f n‖ ≤ Real.exp (-(C * k.k n))

/-- Scale conversion. -/
def ScaleDecimationLaw : Prop :=
  ∀ K : Stage, ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ k : Stage, Retimed K k lam

/-- Gap at the integer scale. -/
def FineGap : Prop :=
  ∀ (σ : Type) [Fintype σ] (a : σ → ℂ),
    ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ lam ∈ Set.Ioo (1 - κ) 1,
    ∀ γ ∈ Set.Ioo ((1 - κ)/lam) 1,
    ∀ (ι : Type) [Fintype ι] (idx : σ → ι)
      (K k : Stage), Retimed K k lam →
    ∀ (q : ℕ → ℝ), k.Little q →
      ∀ᶠ n in atTop, Separates a κ (K.k n) →
        RootGap a (K.k n) (q n) (Real.exp (-(k.k n ^ γ))) ∧
        ValueGap idx a (K.k n) (q n) (Real.exp (-(k.k n ^ γ)))

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
