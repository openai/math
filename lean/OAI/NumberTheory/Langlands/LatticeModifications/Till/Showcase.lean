module

public import OAI.NumberTheory.Langlands.LatticeModifications.RegisterMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Writer

/-!
# Till with a showcase

The showcase venue displays in the till and supports individual marks.
Usually one takes as showcase a suitable paid scene's section category.

We allow a narrower label cone on the showcase because we may need to select
a finite list of payment directions for a comparison. The hypothesis
`pool` about *all marks* doesn't require availability of all payment
directions in this cone. It only requires that marking action lift through
a sealing process.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Till

open CategoryTheory DG Collapse Lab

variable {σ : Type} {L : Lab σ} {d : Direction L}

/-- Display in the till, with availability of lifts of individual marks. -/
structure Showcase (T : Till d) {M : Lab d.desk.ι} (V : Venue M)
    (F : V.C ⟶ T.home.C) : Prop where
  staffed : V.Staffed
  includeTube : M.tube ⊆ d.cone.tube
  leg : V.Leg T.home M (.id _) (.id _) F 1
  pool (e) : ∃ m, Mark.BacksMap m (T.mark e) F

/-- A signature validating a charge in the showcase. For each piece we
may independently exhibit lifts of the required marks signing the formula. -/
def Signed (T : Till d) {M : Lab d.desk.ι} (V : Venue M)
    (F : V.C ⟶ T.home.C) (s : d.desk.Script) (x : V.C.Obj → ℂ) : Prop :=
  ∀ e a, (e,a) ∈ s → ∀ n : ℕ, 0 < n →
    ∃ m, Mark.BacksMap m (T.mark (n • e)) F ∧ V.Sign m (Venue.symbol a) x

end OAI.NumberTheory.Langlands.LatticeModifications.Till
