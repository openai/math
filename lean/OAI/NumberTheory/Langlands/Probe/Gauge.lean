module

public import OAI.NumberTheory.Langlands.Probe.Model

/-!
# Cost gauge (P4 windows:boxerror)

Effective uniformity for applications to probes of fixed dimensions.
The comparison costs below come with no explicit growth bounds.
`Funded` is deliberately pointwise, so can be applied even to a priced
subcategory displaying only for one fixed multivariable parameter.

This file is core statements only.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory

variable {ι : Type}

/-- Uniformity table for probe prices of given dimensions.
Arguments of `recover` and `tests`: active parameter, center of test box,
allowed radius, phase slack. -/
structure Gauge (ι : Type) where
  eval : ℝ → ℝ
  tests : (ι → ℂ) → (ι → ℝ) → ℝ → ℝ → Finset (ι → ℚ)
  recover : (ι → ℂ) → (ι → ℝ) → ℝ → ℝ → ℝ
  eval_pos : ∀ R, 0 < eval R
  recover_pos : ∀ z x r δ, 0 < recover z x r δ

variable {C A : TriCat.{0}} [Fintype ι]

/-- Effective transfer estimates at one value of the parameter. -/
structure Funded (d : ι → ℕ) (B : Gauge ι) (Γ : (ι → ℚ) → C ⥤ A)
    (P : Price A) (V : Price C) (z : ι → ℂ) : Prop where
  eval {x : ι → ℚ} {R : ℝ} (h : ∀ i, |(z i).re + x i| ≤ R * (z i).im) (X) :
    P.mass ((Γ x).obj X) ≤ B.eval R * V.mass X
  near (x) {r δ} : 0 < r → 0 < δ → ∀ t ∈ B.tests z x r δ, ∀ i, |(t i : ℝ) - x i| < r
  recover_lower (x) {r δ} (hr : 0 < r) (hδ : 0 < δ) (X p) {e} (he : 0 ≤ e) :
    (∀ t ∈ B.tests z x r δ, P.mass (P.lower p ((Γ t).obj X)) ≤ e) →
      V.mass (V.lower (p - (left d z x + δ)) X) ≤ B.recover z x r δ * e
  recover_upper (x) {r δ} (hr : 0 < r) (hδ : 0 < δ) (X p) {e} (he : 0 ≤ e) :
    (∀ t ∈ B.tests z x r δ, P.mass (P.upper p ((Γ t).obj X)) ≤ e) →
      V.mass (V.upper (p + (right d z x + δ)) X) ≤ B.recover z x r δ * e

end OAI.NumberTheory.Langlands.Probe
