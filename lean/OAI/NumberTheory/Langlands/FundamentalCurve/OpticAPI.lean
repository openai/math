module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Optic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Focus

/-!
# Koszul observation on a tower
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter

class OpticAPI : Prop where
  optic {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {L : T.Level} {l : t.Label L.K}
    (hl : L.IsTape l)
    {F : Filter (Profile L.K)} [F.NeBot] (hF : F ≤ l.source.focusing 1 1) :
    l.Optic F

namespace Tower.Level.IsTape

export OpticAPI (optic)

end Tower.Level.IsTape
end OAI.NumberTheory.Langlands.FundamentalCurve
