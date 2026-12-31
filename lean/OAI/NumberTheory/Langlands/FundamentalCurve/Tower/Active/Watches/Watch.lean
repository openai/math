module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.SatPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs

/-!
# Product observations

This is a wrapper to speak about observations where the certified
sections are specified by a predicate in the product system.
The integral target subobject is still in a particular active realization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {X Y : B.R.N}
    (e : T.Active y)
    (A : T.Atlas) [A.Valid] (F : Filter (Profile T.K)) {w : ℝ} (hw : 0 ≤ w)

structure Watches (S : Sb (e.F.bundle X).obj) (p : (T.prod J).pred (A.wire hw ⊗ₒ X)) :
    Prop where
  const : (T.const y).mem p
  obs : (e.atlas A).label.source.Obs F w S (e.sat₂ p)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
