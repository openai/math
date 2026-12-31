module
public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands

open Filter
open scoped Ac

variable [GenericKit.{0}] {I : Type*} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : I → Type*}

/-- Growing-width lower bound by fixed-budget arrays on a tier. -/
def WindowLower (c : Capsule C X) (U : UFrame I) (t : ℕ → ∀ i, X i → Prop) (r : ℝ) : Prop :=
  ∀ ε > 0, ∃ n B, ∀ᶠ i in U.f, ∃ (N : ℕ) (x : Fin N → X i),
    (∀ j, t n i (x j)) ∧ (N:ℝ) * c.mass i ≤ B * c.unit i ∧
    ∀ d ≥ 1, (r - ε) * (d * c.unit i) ≤
      rk (Finset.univ.sup fun j => genRed d (c.cut i (x j)))

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
