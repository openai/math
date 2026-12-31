module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Mosaic
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.WireTransverse
import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Transversality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Mosaic

open FundamentalCurve Tower

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {n : ℕ}
  (M : Mosaic T n) [T.ProductLaws]

theorem independent : M.S.sys.Independent := M.out.independent

theorem size (X) : M.S.sys.mass X = len B.R.N X :=
  (M.out.mass_eq X).trans (ProductLaws.mass _ _)

theorem transverse [B.Valid] [Transverse.BaseStrongAPI] :
    M.S.sys.HasTransverse := by
  have := M.independent
  exact (Transverse.BaseStrongAPI.strong B).universal.hasTransverse M.S.sys (funext M.size)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Mosaic
