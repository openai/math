module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumTransfer

/-!
# A direct-array certificate at cell level

For *Arithmetic estimates* §12. Small-witness variant of the array predicate in
OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch.Transfer (see there).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel.Presentation Batch

variable {ι : Type} {W : Env ι} [Sound] {X : ThermalReg W.thermalScale}

/-- Each column choice `x j` is glued to the big array `y` using
small representatives, in both directions by *literal* arrows
(inclusion column and projection row, as in `Laced`). A certificate
of the ordinary cloud direct sum: the class of such a lacing (under
cheapness of J) must
equal the class of the tagged sum (`laced_parcel`, `Laced.unique`).
Calendar: the index type `J i` is finite nonempty at each cloud
index i; `j` ranges over sequences choosing one column. -/
def DigitRing (J : Reg ι) (x : Index J → Cell W X)
    (y : Cell W ((J.post W).prod X)) : Prop :=
  ∃ p q, Laced J X p q ∧
    (∀ j, (p j).Small ∧ (p j).lat = (x j).val) ∧ q.Small ∧ q.lat = y.val

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
