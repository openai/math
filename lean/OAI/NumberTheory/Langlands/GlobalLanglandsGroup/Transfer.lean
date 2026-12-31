module

public import OAI.NumberTheory.Langlands.LocDefs
public import OAI.NumberTheory.Langlands.Param.TimeTrivial
public import OAI.NumberTheory.Langlands.UnitaryDefs

/-!
# Independence of global parameters on the choice of curve

Expressed as existence of a transfer preserving all localizations and simplicity,
unitarity and time-triviality. In applications we also have `LocSM1` (so such a transfer
is automatically unique).
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

class Transfer (K K' : Type)
    [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    [Group K'] [TopologicalSpace K'] [GalCompact K'] [HasLoc K'] : Prop where
  extend {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (ι' : ClosureHom ℚ F) (P : Param (ZF K ι)) :
    ∃ Q : Param (ZF K' ι'), Q.locFin = P.locFin ∧ Q.locInf = P.locInf ∧
      Q.dim = P.dim ∧ (Q.Simple ↔ P.Simple) ∧ (Q.Unitary ↔ P.Unitary) ∧
      (Q.TimeTrivial ↔ P.TimeTrivial)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
