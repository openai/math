module

public import OAI.NumberTheory.Langlands.LineExpr
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedId

/-! Choice with identity fallback -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open ArithmeticIntersections Arith

variable {ι : Type} {C : Ac.{0}} [Tensor C] {S : WireSys C}
    (M : S.ArithModel) (l : ι → M.R.UnitForm)

open Classical in
def resLine : M.LineResolution ι :=
  if h : ∃ H : M.LineResolution ι, H.LineValid l then h.choose
  else ⟨⟨M, .id M.F⟩, l⟩

theorem resLine_valid [LineResolutionAPI] : (M.resLine l).LineValid l := by
  have h := LineResolutionAPI.exists_valid M l
  rw [resLine, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.WireSys.ArithModel
