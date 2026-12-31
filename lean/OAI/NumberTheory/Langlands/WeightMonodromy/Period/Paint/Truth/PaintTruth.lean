module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint
public import OAI.NumberTheory.Langlands.Ainf.Gauss

/-!
# Paint evaluation criterion

What is used of horizontal chip evaluation in the period identities.
Marker-independent ("plain") part.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint

open ArithmeticGeometry.Langlands

open Filter

variable (p : ℕ) [Fact p.Prime]
variable {E : Type} [Field E] [NumberField E]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {d : ℕ} (S : Sheet E G d)

variable {p S} {R : Type*} [Ring R]

/-- Plain evaluation on paint sequences, with the required width properties.
Unit criteria use the energy parameter `v`, with actual unit-width energies up to
a bounded factor. -/
structure Truth (l : Filter ℕ) (h : ℕ → ℕ) (v : ℕ → ℝ)
    (F : (ℕ → Paint p S) →+* R) : Prop where
  away_zero (ha : S.ell ≠ p) (x) : (∀ᶠ i in l, away (x i) = 0) → F x = 0
  adic_zero (ha : S.ell = p) (x) : (∀ᶠ i in l, adic (x i) = 0) → F x = 0
  height (ha : S.ell = p) : F (fun i => p ^ h i) = 0
  deep (ha : S.ell = p) (x : ℕ → unitBall (Tilt p (Cp p))) :
    (∀ r : ℝ, ∀ᶠ i in l, Deep p (x i).val (r * v i)) →
      F (fun i => scalar S (WittVector.teichmuller p (x i))) = 0
  shallow (ha : S.ell = p) (x : ℕ → AinfC p) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Ainf.Low (h i / v i) (x i) (ε * h i)) →
      IsUnit (F fun i => scalar S (x i))

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint
