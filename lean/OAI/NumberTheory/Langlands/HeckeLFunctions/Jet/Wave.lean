module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Photons
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagNRet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.DiagonalNeutral
import OAI.CategoryTheory.Langlands.Prolongation.Return

/-!
# Finite Prolong objects of neutrals are actual, via diagonal return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ArithmeticIntersections Arith CategoryTheory.Langlands.Prolongation

theorem light_of_return [LimitsAPI] [DiagonalAPI] [Serre.Available.{0}]
    (R : Arith) [Full R] [Trimmed R] [DiagNRet R] [LengthComplete R.N] :
    Light R.N := by
  apply Cove.actual
  obtain ⟨S,L,s,l,_,_,_⟩ := LimitsAPI.trim UFrame.omega (fun _ => R)
  obtain ⟨m,⟨d⟩⟩ := DiagonalAPI.diag l.pass
  exact cove_of_return UFrame.omega_le_atTop l.pass.neutralT
    l.pass.neutral_exact l.pass.tendsto_len_neutral d.neutralTI.toAI (DiagNRet.ret d)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
