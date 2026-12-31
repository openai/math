module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagMeetGerm
public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CleanGerm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic

/-!
# Transfer Lie overlaps to the diagonal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

namespace Level.IsTape

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
    [TowerCompletionAPI] [LevelSourceAPI]
    {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
    (hl : (Level.lie q).IsTape l) {w : ℝ} (hw : 0 ≤ w)

def notch (x : Profile q.G) : T.unary.pred (hl.tape.neutral hw).inN :=
  ⟨_, (Level.lie q).quotient.sub_le (hl.mem_kernel hw x)⟩

theorem act_notch (x : Profile q.G) (z : T.Z) :
    T.D.action.act z (hl.notch hw x) =
      hl.notch hw (x.right (TimeGroup.map q.proj z)) := by
  apply T.D.sub.incl.injective
  rw [← T.D.eval_incl]
  exact ((Level.lie q).quotient.eval z (hl.mem_kernel hw x)).trans
    (hl.eval_kernel hw x _)

variable [HaveUnaryGerm] [T.ProductLaws]

theorem transfer (hi : i ≠ y) (z : T.Z) (s : ℝ) (x a : Profile q.G) (c : ℝ)
    (h : ∀ᶠ p in cofinite, ∀ e : B.P.Eval p,
      let m := deltaPrime p * scale z
      let k := TimeGroup.map q.proj z * ((T.motion q).alpha p e)⁻¹
      e.tapeOverlap (B.prime p).canSpec l w (m*s) x (a.right k) = m*c) :
    T.diagMeet y i z s (hl.notch hw x) (hl.notch hw a) = c := by
  obtain ⟨γ,θ,hθ,hk⟩ := clean_germ q
  refine tendsto_nhds_unique (diagMeet_germ hi γ θ hθ z s _ _)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [γ.tendsto_prime.eventually h] with i hi
  dsimp only
  rw [hl.act_notch,mul_assoc z,map_mul,hk]
  rw [eq_div_iff (mul_pos (deltaPrime_pos _) (scale_pos _)).ne',mul_comm c]
  exact (hi i.2.2).symm

end Level.IsTape
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
