module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Day
public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowTransition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.Read
import OAI.NumberTheory.Langlands.WindowLeft
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
Single-window cylinder formula and package.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : R.Place} (e : v.Eval) (s : Specialization v)
  [s.Good] [RankQuotients.{0}] [SpCylAPI] (a b : ℝ)

theorem brace {A B : R.B} (p : (e.chamber a b).pred A) (q : R.gen.rankPP.pred B) :
    Langlands.gap ((e.chamberTensor a b).cyl B p)
      ((e.chamberTensor a b).lcyl A (e.atSp s a b q)) =
    rk p * Langlands.gap ⊤ q := by
  obtain ⟨x, rfl⟩ := (e.Q a b).surj p
  rw [← e.Q_cyl, atSp, ← (e.chamberTensor_compat a b).lcyl]
  change (e.chamber a b).len.gap _ _ = _
  rw [RankQuot.gap_app, redTensor_cyl, redTensor_lcyl]
  let fam := (SpCylAPI.family s a b B A).right
  have z := fam.mixed_of_ge e (Y := ⊤) (Z := q) le_top x ⊥
  rw [fam.col_top, fam.row_bot, top_inf_eq, sup_bot_eq] at z
  refine z.trans ?_
  rw [mul_comm, Langlands.gap, top_inf_eq]
  congr 1
  rw [RankPP.rk_eq, RankQuot.len_app]
  change (e.redLen a b).gap x ⊥ = _
  rw [RawPP.Length.gap, inf_bot_eq, RawPP.Length.bot, sub_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open ArithmeticIntersections Arith

theorem chamber_brace [RankQuotients.{0}] [SpCylAPI]
    {R : Arith} {v : R.Place} (e : v.Eval) (s : Specialization v) [s.Good]
    {C : Ac.{0}} [Tensor C] {S : WireSys C}
    {F : TFun C R.B} (f : S.Emb (R.wireOver F))
    (d : ℝ) {X Y : C} (p : (chamber e s f d).pred X) (q : S.pred Y) :
    let Q := chamber e s f d
    gap (Q.ten.cyl Y p) (Q.ten.lcyl X (Q.sp q)) = rk p * gap ⊤ q := by
  change gap (α := (e.chamber (-d) 0).pred (F (tObj X Y)))
    (((e.chamberTensor (-d) 0).pull F).cyl Y p)
    (((e.chamberTensor (-d) 0).pull F).lcyl X (e.atSp s (-d) 0 (f q))) = _
  rw [TensorPP.pull_cyl, TensorPP.pull_lcyl]
  refine ((e.chamber (-d) 0).gap_map_hom (F.mul X Y) ..).trans ?_
  refine (e.brace ..).trans ?_
  rw [← f.gap_app, f.app_top]

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

theorem noon [RankQuotients.{0}] [ChamberGrade] [SpCylAPI]
    [ResolutionAPI false] [T.WireTransition] [Spot B.R] [TraceKit B.R]
    (L : T.Level) [L.CoreScores] [L.CompactLaws] [L.CompactReadLaws]
    (good : ∀ v, (B.compact v).canSpec.Good) : L.Day := by
  have := good
  have k : ∀ χ : L.CompactPt, WinRead.Slices χ.read :=
    fun χ => WinRead.chamber_slices _ _ _ ((L.compactCalendar.lines χ).good)
  exact {
    house_mass := Panel.house L
    panel_tr := Panel.tr L
    panel_fn := Panel.fn L
    panel_ker := Panel.ker L
    panel_ran := Panel.ran L
    reads χ := DayRead.reads χ (k χ)
    braces χ := WinRead.chamber_brace _ _ _
    dimming χ _ h := (k χ).dim (L.compactCalendar.tangent χ) h
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
