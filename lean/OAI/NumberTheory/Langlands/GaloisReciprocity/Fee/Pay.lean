module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs

/-!
# Layered fees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fee

variable {S : Static} {X : Screen S} (p : Fee X) {A : Alphabet}

/-- Signed layered fee; used on bounded flags. (Like Lovász, junk value
possible in general for unbounded flags.) -/
def pay (F : X.Flag A) : EReal :=
  -(p.degree A).lovasz F

/-- Layered fee integrated starting at `-R`, for a bounded flag with scores
at least `-R`. -/
def toll (R : ℝ) (F : X.Flag A) : EReal :=
  p.pay F + ↑(R * p.total : ℝ)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fee
