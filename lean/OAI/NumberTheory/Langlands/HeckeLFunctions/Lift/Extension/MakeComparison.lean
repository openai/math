module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Comparison
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverMap

/-! # Building comparisons of extensions -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

open CategoryTheory FundamentalCurve.Sites

variable {k : Type} [CommRing k] {D D' : Display k} {P P' : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
variable (E : Extension D P) (E' : Extension D' P') {F : DisplayMap D' D}
variable [IsSite D] [IsSite D']

/-- Make a comparison from preservation of presentations. -/
def makeComparison (t : VMor F E.T E'.T) (d : VMor F E.D E'.D) (φ : P →ₗ[ℝ] P')
    (h : ∀ ⦃X x p y⦄, E.Presented x p y → E'.Presented (t.app X x) (φ p) (d.app X y)) :
    E.Comparison E' F :=
  have hl : ∀ ⦃X x p y⦄, E.Lifted x p y → E'.Lifted (t.app X x) (φ p) (d.app X y) :=
    fun _ _ _ _ h' => (Locally.comap F h').mono fun _ _ hh => by
      rw [t.natural, d.natural]
      exact h hh
  { t, d, p := φ, lifted := hl
    lifts := fun _ _ _ h' => (Locally.comap F h').mono fun _ _ ⟨_,hh⟩ => by
      rw [t.natural]
      exact ⟨_,hl hh⟩ }

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension
