module

public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.Base.Impl

/-!
# Validity of an arithmetic base

The predicate `Good` has unexposed body, to keep dependencies local.
-/

namespace OAI.NumberTheory.Langlands

namespace Base

/-- An existentially closed separating reduced arithmetic as in `exist:prescribed`
of Paper 1. Separating with thresholds given by the second argument. Ordinary
coordinates required to *exist* for the given places and scalar. -/
public def Good (B : Base) (D : ℝ → ℕ) : Prop :=
  B.Regular ∧ B.Conditions D

@[expose] public section

/-- Good for some thresholds. -/
class Valid (B : Base) : Prop where
  exists_good : ∃ D, B.Good D

theorem Good.valid {B : Base} {D} (h : B.Good D) : B.Valid := ⟨D, h⟩

instance (B : Base) [B.Valid] : B.Regular := by
  obtain ⟨_, h⟩ := Valid.exists_good (B := B)
  exact h.1

end

end Base

/-- A valid arithmetic base exists. -/
public class HaveBase : Prop where
  valid : ∃ B : Base, B.Valid

end OAI.NumberTheory.Langlands
