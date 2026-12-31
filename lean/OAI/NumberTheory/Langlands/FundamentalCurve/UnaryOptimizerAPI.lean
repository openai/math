module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.See
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Focus

/-! # Optimizer for visible integral subobjects -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter

/-- On a level tape, for a visible integral subobject, the ambient
capacity is witnessed by a rational core cut. -/
class UnaryOptimizerAPI : Prop where
  attains {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
      {L : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label L.K}
      (hl : L.IsTape l) (hu : t.uses = Set.univ)
      {F : Filter (Profile L.K)} [F.NeBot] (hF : F ≤ l.source.focusing 1 1)
      {A : B.R.Bundle} {U : Sb A.obj} (h : l.source.Sees F U) (w : ℝ) :
    ∃ Y, L.sample.Core A Y ∧ A.Rational Y ∧
      B.R.chi w (U ⊓ A.sat Y : Sb _).obj = B.R.capacity w U.obj

end OAI.NumberTheory.Langlands.FundamentalCurve
