module

public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-! # ℚ-linearity descends to a Serre quotient -/

public section

namespace OAI.NumberTheory.Langlands.Serre.Quo

variable {C : Ac} [Abel C] [QLinear C] {S : Serre C} (Q : S.Quo)

instance : QLinear Q.cat where
  isIso_nsmul_aid X n hn := by
    have h := Q.F.map_isIso (QLinear.isIso_nsmul_aid (Q.repr X) n hn)
    have e : Q.F.map (n • aid (Q.repr X)) = n • aid X :=
      map_nsmul (Q.F.mapHom _ _) _ _
    exact e ▸ h

end OAI.NumberTheory.Langlands.Serre.Quo
