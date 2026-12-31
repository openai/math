module

public import OAI.NumberTheory.Langlands.PairProof
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.GlobalCharacterTheory

/-! Bridge lemmas for assembling RS pair factors. -/

public section

namespace OAI.NumberTheory.Langlands.RS

theorem bzBridge [HasNonarchAdmissibility] : BZBridge where
  dual π := π.toIrr_dual
  conjugate π := π.toIrr_dual.symm.trans π.toIrr_dual_eq_conjugate
  unitarizable π := π.unitarizable_toIrr

theorem shiftBridge : ShiftBridge where
  dual h := h.shifts_dual
  nonneg h _ hm := h.shifts_re_nonneg hm
  norm P := P.norm_archEps

theorem discriminantLaw (F : Type) [Field F] [NumberField F] : DiscriminantLaw F where
  nontrivial _ := stdCharacter_ne_one _
  cofinite := eventually_conductor_stdCharacter F
  product := discr_eq_prod_conductor F

end OAI.NumberTheory.Langlands.RS
