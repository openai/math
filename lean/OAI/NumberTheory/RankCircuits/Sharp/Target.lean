module

public import OAI.NumberTheory.RankCircuits.Sharp.Batch
public import OAI.NumberTheory.RankCircuits.Analytic.Box

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Real Module
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene}

open scoped Classical in
/-- Log discriminant cost multiplier (relative to rdLog/2). -/
def discFactor (m : ℕ) : ℝ :=
  if ∃ k : ℕ, m = 2 ^ k then 1 else 4

/-- Supplies requested from Sharp by the station part of the proof. -/
structure Packets (P : Setup F S) (C : ℝ) : Prop where
  branch
      (ι : F →+* F) (b : Band) (ratio : b.b ≤ 2 * b.a) (m : ℕ) (hm : 0 < m)
      (w : ℝ) (hw : HR.rad F ≤ exp w) (B : Finset (𝓞 F)) (hne : B.Nonempty)
      (size : ∀ a ∈ B, ∀ σ : Arch F, ‖σ a‖ ≤ exp w)
      (g : ℝ) (hg : 1 ≤ g) :
    ∃ x : Batch P F, x.Tagged ι b m ∧ (∀ a i, x.signal a i ∈ B) ∧
      log B.card - m*b.ell - finrank ℚ F * m * exp (-g) ≤ x.e ∧
      x.h ≤ m * b.mu *
        (w + m * (discFactor m * (rdLog F / 2) + C * log (2 / b.ell)) +
          C * g^6 / b.ell)

  allColors
      (b : Band) (ratio : b.b ≤ 2 * b.a) (m : ℕ) (hm : 0 < m)
      {I : Type} [Fintype I] (v : Basis I ℤ (𝓞 F))
      (w : ℝ) (hw : 0 ≤ w) (B : Finset ℤ) (hne : B.Nonempty)
      (size : ∀ a ∈ B, |(a : ℝ)| ≤ exp w)
      (g : ℝ) (hg : 1 ≤ g) :
    ∃ x : Batch P F, (∀ ι : F →+* F, x.Tagged ι b m) ∧
      (∀ a i j, v.repr (x.signal a i) j ∈ B) ∧
      finrank ℚ F * (log B.card - m*b.ell - m * exp (-g)) ≤ x.e ∧
      x.h ≤ finrank ℚ F * (m * b.mu) *
        (w + m * (C * log (2 / b.ell)) + C * g^6 / b.ell)

end OAI.NumberTheory.RankCircuits.Sharp
