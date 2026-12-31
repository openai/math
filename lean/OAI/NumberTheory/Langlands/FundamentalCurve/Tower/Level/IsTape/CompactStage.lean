module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.UnaryFocus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Focus.Path.Lit.FocusStage
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactResolve
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMixed
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ArcPrefix
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.BaseAmbient

/-! Opening the compact screen. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Tower.Level.IsTape

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open _root_.MeasureTheory
open ArithmeticIntersections Arith _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {v : Option Nat.Primes} {d : L.CompactPt → ℝ}

variable [HaveCompactRead] [HaveMixed] [WindowCore] [HaveCanSpec]
    [B.Valid] [T.Valid]


omit [HaveCompactRead] [WindowCore] [HaveCanSpec] in
theorem screen (L : T.Level) (v) (d) :
    Screen (L.compactLaw v) (B.compact v).law (L.compactPt v) d :=
  Screen.all ⟨(L.continuous_compactPt v).measurable, (L.compactLaw_eq_map v).symm⟩ d

variable [B.R.TraceKit] [FocusSlopeAPI] [DeviationAPI]
    [ChamberGrade] [EvalRank] [RedSpTensor]

theorem lit (q : Nat.Primes) (hd : Arc.EndDate (L.compactLaw v) w d) :
    (hl.path q).Lit (L.compactLaw v) (B.compact v).law (L.compactPt v) w d
      (receive L v d) where
  date := hd
  screen := screen ..
  opened := by
    have eq : Focus.law (B.compact v) = (B.compact v).law := by
      rw [Focus.law, HaveCompact.weight, ENNReal.ofReal_one, one_smul]
    rw [← eq]
    apply (hl.realized q).open_path (s := (B.compact v).canSpec)
    · rw [eq]
      exact (screen _ _ d).integrable hd.integrable
    · exact fun e => hd.nonneg _
    · exact fun e => (L.evalRead_tangent v e).good _
    · exact fun e => (L.evalRead_tangent v e).lights _
  layered e := (WinRead.chamber_lines e (B.compact v).canSpec
    (F := B.R.nInclT) L.D.sub.incl).layered _

end Tower.Level.IsTape
end OAI.NumberTheory.Langlands.FundamentalCurve
