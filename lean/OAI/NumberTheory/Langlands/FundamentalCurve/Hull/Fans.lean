module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Tests
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Factorizations on the pre side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Reactor
open scoped Ac

variable {G : Ac.{0}} [Abel G]

/-- The spokes of a factorization. -/
def Fans (X : G) {R : G} (P J : Bool → Sb R) (h : Bool → Bool → Mor R R) : Prop :=
  ∃ A B : Bool → G, ∃ i : ∀ j, Mor (A j) R, ∃ p : ∀ k, Mor R (B k),
    ∃ l : ∀ j, Mor (A j) X, ∃ r : ∀ k, Mor X (B k),
    (∀ j, (i j).Monic) ∧ (∀ k, (p k).Epic) ∧
    (∀ j, (i j).range = P j) ∧ (∀ k, (p k).ker = J k) ∧
    ∀ j k, Edge j k → l j ≫ₐ r k = i j ≫ₐ h j k ≫ₐ p k

/-- A subobject has the length of `m` copies of `Y`. -/
def Weight (Y : G) (m : ℕ) {R : G} (P : Sb R) : Prop :=
  ∀ ℓ : Length G ℝ, ℓ.sb P = m * ℓ Y

/-- Local pre-side algebra specification. -/
structure LocalPre (Y : G) (m n : Bool → ℕ)
    (X : G) {R : G} (P J : Bool → Sb R) (h : Bool → Bool → Mor R R) : Prop where
  fans : Fans X P J h
  weightP (j) : Weight Y (m j) (P j)
  weightJ (k) : Weight Y (n k) (J k)

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
