module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.See
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Focus

/-!
# Perfect vision in the unary setting

A standalone dimension formula for observations, extending P1
transfer of kernel sections from generic cuts to integral objects
that are asymptotically visible.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter
open scoped Ac

class StandaloneAPI : Prop where
  perfect
    {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {L : T.Level} {l : t.Label L.K}
    (hl : L.IsTape l) (hu : t.uses = Set.univ)
    {F : Filter (Profile L.K)} [F.NeBot] (hF : F ≤ l.source.focusing 1 1)
    {X : B.R.C} {S : Sb X} (h : l.source.Sees F S)
    {w : ℝ} (hw : 0 < w) :
    l.source.Perfect F w S

namespace Tower.Level.IsTape

export StandaloneAPI (perfect)

end Tower.Level.IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve
