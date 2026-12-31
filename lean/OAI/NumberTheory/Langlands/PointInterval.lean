module

public import OAI.NumberTheory.Langlands.AF.Generates

/-!
# Interval exposure
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- Bundle `I` as a saturated subquotient of `Y`. -/
def IsInterval (I Y : R.C) : Prop :=
  ∃ (X Z : R.C) (_ : IsBundle X) (_ : IsBundle Z)
    (i : Mor X Y) (g : Mor Y Z) (q : Mor X I), ShortExactA i g ∧ q.Epic

class IntervalAPI : Prop where
  interval {R : Arith} (A B : R.Bundle) :
    A.form.Interval B.form → IsInterval B.obj A.obj

theorem _root_.OAI.NumberTheory.Langlands.AF.FormGenerates.interval_bundle [IntervalAPI] {C : Ac}
    {F : AF C R.B} (g : F.FormGenerates false) (I : R.C) [IsBundle I] :
    ∃ X, IsInterval I (F.bundle X).obj := by
  obtain ⟨X,h⟩ := g.interval (Bundle.of I).form
  exact ⟨X,IntervalAPI.interval _ _ h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
