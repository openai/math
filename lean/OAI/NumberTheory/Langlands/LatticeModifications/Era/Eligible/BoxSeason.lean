module

public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Era
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusPrune
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-!
# Season eligibility: word-side prerequisites

In addition there are common geometric prerequisites, independent of the
word. In particular the offset geometry (how thin plaques need to be) may
depend on the color bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open FieldSetup MGL Filter

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I}

namespace Era

variable (r : Station I l y) (E : Era r.v Z J)

/-- Word-side eligibility to sell through an entire season. -/
structure Eligible (U : UFrame I) (V : UFrame J) (B : ℕ → ℝ) (P : Reserve)
    (A : Badges) : Prop where
  valid : r.Valid U A
  slots : A.slots = Z
  staff : ∀ᶠ j in V.f, ∀ c, ((E.batch j).stand c).Staffed r A U
  accepts : ∀ k ∈ Z, ∀ f, r.Fast U A k f →
    ‖r.s0.color f.col‖ < B k ∧ ∃ n, P f n = true

end Era

end OAI.NumberTheory.Langlands.LatticeModifications
