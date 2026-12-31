module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.DiagErode
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Halo
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HaloLength
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Ultimate diagonal overlap
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter TimeGroup
open scoped Ac

namespace Level.IsTape

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
    [TowerCompletionAPI] [LevelSourceAPI]
    {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
    (hl : (Level.lie q).IsTape l) {w : ℝ} (hw : 0 ≤ w)
    [HaveUnaryGerm] [HaveContact] [T.ProductLaws]
    (hn : Halo T) (hi : i ≠ y)

include hn hi

theorem ultimate (z : T.Z) {s : ℝ} (hs : 0 ≤ s) {x a : Profile q.G}
    (hx : a.mass + x.mass ≤ w)
    (hp : ∀ b c, 0 < a b → 0 < x c → scale b * (a b + x c) ≤ s) :
    T.diagMeet y i z s (hl.notch hw x) (hl.notch hw a) =
      t.mult * a.interaction x (TimeGroup.map q.proj z) := by
  refine hl.transfer hw hi z s x a _ ?_
  filter_upwards [hn q _ (HaloLength.compact (TimeGroup.map q.proj z) a x)
    (Set.mem_insert ..)] with p h e
  dsimp only
  rw [Place.Eval.tapeOverlap,Place.Eval.overlap_comm, ← Place.Eval.tapeOverlap,
    scale_step q p e]
  exact HaloLength.length (hl.overlapLaw_prime p e) _ _ (h e).1 (logPrime_pos p).le
    (h e).2 hl.rankedPackets.pos.le hx hs hp (Place.Eval.overlap_nonneg ..)

end Level.IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
