module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Needle

/-!
# Single prime contact on translated compacts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter TimeGroup
open scoped Ac

open scoped Pointwise

variable [HaveContact] {B : Base} [B.Valid]

def Halo (T : Tower B) [T.Valid] : Prop :=
  ∀ (q : LieQuotient T.K) (K : Set (TimeGroup q.G)), IsCompact K → 1 ∈ K →
    ∀ᶠ p in cofinite, ∀ e : B.P.Eval p,
      let h := (T.motion q).alpha p e
      1 ∉ {h} * K ∧
      ((Level.lie q).primeContact p e).restrict ({h} * K) =
        ENNReal.ofReal (logPrime p) • Measure.dirac h

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
