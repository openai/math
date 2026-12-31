module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
public import OAI.NumberTheory.Langlands.ToProfile

/-!
# Supply of mills with splittings at arbitrary width
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

namespace Mill

variable {q : LieQuotient T.K} (m : Mill q) (L : T.Level)

/-- Splitting for one profile on a mill. -/
structure Splitting (A : Profile q.G) (K Q : B.R.NG) where
  i : Mor K m.wire
  r : Mor m.wire K
  p : Mor m.wire Q
  s : Mor Q m.wire
  into : m.Into L A i
  onto : m.Onto L A p
  strict_r : L.wires.score.Strict r
  strict_s : L.wires.score.Strict s
  ir : i ≫ₐ r = aid _
  sp : s ≫ₐ p = aid _
  total : (r ≫ₐ i) + (p ≫ₐ s) = aid _

/-- Simultaneously split with prescribed wires for all the profiles (e.g.,
if the appropriate ranks coincide we can have the same wire). -/
def Splits (S : Set (Profile q.G)) (W : ℝ → B.R.NG) : Prop :=
  ∀ A ∈ S, Nonempty (m.Splitting L A (W (m.w - A.mass)) (W A.mass))

end Mill


/-- A mill splitting a countable list of profiles. Here smooth, so no
further regularity is asked. -/
def Level.Vault (L : T.Level) : Prop :=
  ∀ ⦃q : LieQuotient T.K⦄, lie q ≤ L → ∀ ⦃w : ℝ⦄, 0 ≤ w →
    ∀ (S : Set (Pattern (TimeGroup q.G))), S.Countable →
    (∀ A ∈ S, A.IsProfile ∧ A.toProfile.mass ≤ w) →
    ∃ (m : Mill q) (W : ℝ → B.R.NG), m.w = w ∧ 0 < m.mult ∧
      m.r = 1/50 ∧ m.l.Phase (T.motion q) ∧
      m.Splits L (Pattern.toProfile '' S) W

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
