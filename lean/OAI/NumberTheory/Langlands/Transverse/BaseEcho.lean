module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseTails
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.Transverse.Echo.StairConclusion
import OAI.NumberTheory.Langlands.TransverseWeight

/-!
# Echoes and tails in arithmetic bases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac


open ArithmeticIntersections.Arith

variable [NeutralEchoAPI] [ECRetAPI]

theorem baseEcho (B : Base) [B.Valid] [B.R.NeutralTensor] :
    Nonempty (Echo (len B.R.N)) := by
  obtain ⟨_,h⟩ := B.exists_ec
  let := h.diagRet
  let := NeutralEchoAPI.of_ret B.R
  exact NeutralEchoAPI.echo B.R

theorem baseTailsAPI : BaseTailsAPI where
  tails B _ _ := (baseEcho B).some.tails (weighting_len _)

end OAI.NumberTheory.Langlands.Transverse
