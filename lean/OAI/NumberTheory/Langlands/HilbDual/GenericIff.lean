module

public import OAI.NumberTheory.Langlands.RSGeneric
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.BZ.WhittakerBasic

/-! Genericity of unitary dual members and their smooth modules. -/

public section

namespace OAI.NumberTheory.Langlands.HilbDual

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
  (π : HilbDual (MGL n K))

theorem generic_arch [IsArch K] :
    π.Generic ↔ Arch.Generic π.rep :=
  π.rep.generic_arch

theorem generic_iff_toIrr [IsUltrametricDist K] [HasNonarchAdmissibility] :
    π.Generic ↔ π.toIrr.Generic := by
  rw [Generic, HilbRep.generic_nonarch, BZ.Irr.Generic]
  exact exists_congr fun _ =>
    and_congr_right fun _ => (BZ.wh_ne_bot_iff_of_iso π.rep_toIrr).symm

end OAI.NumberTheory.Langlands.HilbDual
