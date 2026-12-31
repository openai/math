module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.DiagErode
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal.DiagSeeps
public import OAI.NumberTheory.Langlands.FundamentalCurve.DeepDiagonal
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Deep diagonal leakage via erosion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter TimeGroup
open scoped Ac

variable [HaveDiagActual] [ActiveAPI]

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
    [TowerCompletionAPI] [LevelSourceAPI]
    {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
    (hl : (Level.lie q).IsTape l) {w : ℝ} (hw : 0 ≤ w)

namespace Level.IsTape

omit [ActiveAPI] [TowerCompletionAPI] [LevelSourceAPI] in
private theorem trivial_x (hi : i ≠ y) (z : T.Z) {s : ℝ} (hs : 0 ≤ s)
    {x a : T.unary.pred X} (hx : s * Ranked.rk x = 0) :
    T.diagMeet y i z s x a = s * (T.unary.mass X - Ranked.rk a) := by
  have g := ((T.diagLaws hi).tangent z).good s
  have h : (T.diagRead y i z s).sp (T.axis i x) = ⊥ := by
    refine (eq_of_le_of_rk_ge bot_le ?_).symm
    rw [g.rk_sp,max_eq_left hs,WireSys.Emb.rk_app,hx,RankPP.rk_bot]
  rw [diagMeet]
  rw [h,bot_sup_eq,g.rk_sp,max_eq_left hs,WireSys.Emb.rk_app,(T.axis y).mass_eq,mul_sub]

omit [HaveDiagActual] [ActiveAPI] [B.Valid] [B.R.NeutralTensor] [T.Valid]
  [SecondCountableTopology T.K] [TowerCompletionAPI] [LevelSourceAPI] in
private theorem smaller (v : TimeGroup q.G) {a x : Profile q.G}
    (h : ∀ b, 0 < a b → 0 < scale b * (x (b*v) - a b)) :
    a.mass ≤ x.mass := by
  rw [← x.mass_right v⁻¹]
  refine Profile.mass_le_mass (fun b => ?_)
  rw [Profile.right_apply,inv_inv]
  rcases lt_or_ge 0 (a b) with h'|h'
  · exact (sub_pos.mp (pos_of_mul_pos_right (h b h') (scale_pos _).le)).le
  · exact h'.trans (x.nonneg _)

variable [HaveContact]

theorem pass (hn : Needle T) (hi : i ≠ y) (z : T.Z) {s : ℝ} (hs : 0 ≤ s)
    {x a : Profile q.G}
    (h : 0 < s → ∀ b, 0 < a b →
      s ≤ scale b * (x (b * TimeGroup.map q.proj z) - a b)) :
    T.diagMeet y i z s (hl.notch hw x) (hl.notch hw a) =
      s * (T.unary.mass (hl.tape.neutral hw).inN - Ranked.rk (hl.notch hw a)) := by
  rcases hs.eq_or_lt with hs0|hs0
  · exact trivial_x hi z hs (by rw [← hs0,zero_mul])
  rcases le_total w x.mass with hx|hx
  · refine trivial_x hi z hs ?_
    have r : Ranked.rk (hl.notch hw x) = _ := hl.source_good.rk_ker hw x
    rw [r,max_eq_right (sub_nonpos.mpr hx),mul_zero,mul_zero]
  have ha := le_trans (smaller _ (fun b hb => hs0.trans_le (h hs0 b hb))) hx
  rw [hl.erode_pass hw hn hi z hs hx ha h, (T.axis y).mass_eq,T.mass_prod]
  have eq := hl.rankedPackets.codim w hw a
  rw [min_eq_right ha] at eq
  rw [← eq]
  rfl

omit [HaveDiagActual] [ActiveAPI] [HaveContact] in
theorem prod_notch (x : Profile q.G) :
    hl.prodKernel i hw x = T.axis i (hl.notch hw x) :=
  T.enter_incl i (hl.notch hw x)

end Level.IsTape


theorem deep_of_needle [HaveContact] [Base.BallotAPI] {e : T.Active y} [e.Valid]
    (d : e.Diagonal) [d.Good] [e.R.TraceKit] (hn : Needle T) : d.Deep := by
  constructor
  intro i hi _ _ _ _ hl x a b h _ hw
  rw [hl.prod_notch, hl.prod_notch]
  exact fun ha => d.seepage hi b
    (((e.clear_iff _).mpr (T.axis_const hi.symm _)).asRat) ha
    (h.mono fun z hz => hl.pass hw hn hi z (b.nonneg _) hz)
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
