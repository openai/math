module

public import OAI.NumberTheory.Langlands.HilbDual.BZIrr
public import OAI.NumberTheory.Langlands.LocalFieldBasic

/-!
# Nonarchimedean admissibility (API)

Families considered: irreducible unitary representations of local GL. The proof may
*use* algebraic admissibility from BZ; no dependence in the opposite direction intended.
-/

public section

namespace OAI.NumberTheory.Langlands

class HasNonarchAdmissibility : Prop where
  theory {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : ℕ} {π : HilbRep (MGL n K)} (hu : π.Unitary) (hi : π.Irred) :
    π.sm.Admissible ∧ π.sm.Irred

variable [HasNonarchAdmissibility]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n : ℕ}

namespace HilbRep

theorem sm_admissible {π : HilbRep (MGL n K)} (hu : π.Unitary) (hi : π.Irred) :
    π.sm.Admissible :=
  (HasNonarchAdmissibility.theory hu hi).1

theorem sm_irred {π : HilbRep (MGL n K)} (hu : π.Unitary) (hi : π.Irred) :
    π.sm.Irred :=
  (HasNonarchAdmissibility.theory hu hi).2

end HilbRep

namespace HilbDual

variable (π : HilbDual (MGL n K))

theorem sm_admissible : π.rep.sm.Admissible :=
  HilbRep.sm_admissible π.unitary π.irred

theorem sm_irred : π.rep.sm.Irred :=
  HilbRep.sm_irred π.unitary π.irred

theorem rep_toIrr : π.toIrr.rep.IsIso π.rep.sm :=
  BZ.Irr.isIso_ofRep π.sm_irred

end HilbDual
end OAI.NumberTheory.Langlands
