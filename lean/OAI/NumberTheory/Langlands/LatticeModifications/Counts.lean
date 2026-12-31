module

public import OAI.NumberTheory.Langlands.LatticeModifications.RegisterMark

/-!
# Paying away from the origin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab MvPolynomial
open scoped NNRat

namespace Register

variable {σ : Type} {L : Lab σ} {d : Direction L}
  (R : Register d)

/-- Payment at the real label a, instead of the origin. -/
def payAt (a : d.desk.ι → ℝ) (s : d.desk.Script) (X : R.home.C.Obj) :=
  eval (-rc a) (R.read s X)

@[simp] lemma payAt_zero (s X) : R.payAt 0 s X = R.pay s X := by
  simp [payAt,pay]

/-- Strengthened payment bound at any real label. -/
structure Counts (dim : ℕ) : Prop where
  bound {s} {t r y} (hc : d.Cheap s t r y) (a) (X) :
    ‖R.payAt a s X‖ ≤ (tariff dim).bill t r * (R.home.P.fare (rc a + ic y) X).m

end Register

class CountsLaw : Prop where
  counts {σ : Type} {L : Lab σ} {d : Direction L} [Module ℚ≥0 d.desk.E]
    {T : Till d} {dim : ℕ} : T.Equipped dim → T.register.Counts dim

end OAI.NumberTheory.Langlands.LatticeModifications
