module

public import OAI.NumberTheory.Langlands.PointInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Interval exposure through an actual subobject
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

theorem IsInterval.expose {I Y : R.C} (h : IsInterval I Y) :
    ∃ V : Sb Y, IsBundle V.quot ∧ ∃ p : Mor V.obj I, p.Epic := by
  obtain ⟨X,Z,_,_,i,g,q,hs,hq⟩ := h
  have hi : i.factor.IsIso := Mor.isIso_iff.mpr
    ⟨Mor.monic_iff_ker.mpr (i.ker_factor.trans (Mor.monic_iff_ker.mp hs.monic)),
    i.factor_epic⟩
  refine ⟨i.range, ?_, hi.iso.inv ≫ₐ q, hi.iso.inv_epic.seq hq⟩
  rw [show i.range = g.ker from hs.exact.range]
  exact IsBundle.of_monic g.quotKerIsoRange.hom_monic

theorem exposeInterval [IntervalAPI] (A B : R.Bundle) (h : A.form.Interval B.form) :
    ∃ V : Sb A.obj, IsBundle V.quot ∧ ∃ p : Mor V.obj B.obj, p.Epic :=
  (IntervalAPI.interval _ _ h).expose

end OAI.NumberTheory.Langlands.FundamentalCurve
