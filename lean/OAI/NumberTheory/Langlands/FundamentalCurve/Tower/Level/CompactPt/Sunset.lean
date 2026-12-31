module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Day
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-!
The two evaluations, window and residue.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

namespace CompactPt

variable [RankQuotients.{0}] {L : T.Level} [L.CompactLaws] [L.CompactReadLaws]
  (χ : L.CompactPt)

omit [SecondCountableTopology T.K] in section

theorem tangent_read : WinRead.Tangent χ.read L.constants χ.residue :=
  L.compactCalendar.tangent χ

theorem good_read (d) : (χ.read d).Good d := χ.tangent_read.good d

abbrev glass (d) : Obs L.unary.toRankPP (χ.read d).toRankPP :=
  (χ.good_read d).obs

abbrev gloss : Obs L.unary.toRankPP L.unary.toRankPP := χ.tangent_read.obs

end

variable [L.Day] {X Y : B.R.NG}

theorem glass_good {f : Mor X Y} (hf : L.wires.Strict f) {d} (hd : 0 ≤ d) :
    (χ.glass d).GoodFn (L.panel f) :=
  ⟨panel_fn hf.rat, (χ.reads hd).fn hf⟩

theorem glass_rank {f : Mor X Y} (hf : L.wires.Strict f) {d} (hd : 0 ≤ d) :
    rk ((χ.read d).ran ((χ.read d).sp (L.panel f))) = d * L.wires.score.q χ.pt d f := by
  have e := (χ.reads hd).grade hf le_rfl hd (zero_add d).le
  have last : (χ.cabin d).age d Y = ⊥ := by
    symm
    refine eq_of_le_of_rk_ge bot_le ?_
    change rk ((χ.read d).mark d _) ≤ _
    simp [(χ.good_read d).rk_mark]
  rw [(χ.reads hd).age_zero, (χ.read d).image_top, zero_add, last,
    gap, inf_bot_eq, RankPP.rk_bot, sub_zero] at e
  exact e

theorem glass_gap [L.CoreScores] {f g : Mor X Y} (hf : L.wires.Strict f) (hg : L.wires.Strict g)
    {d} (hd : 0 ≤ d) :
    gap ((χ.read d).sp (L.panel f)) ((χ.read d).sp (L.panel g)) =
      d * L.wires.score.q χ.pt d (f - g) := by
  have h := χ.reads hd
  have e := (h.fn hg).toll_plus (h.fn (hf.sub hg)) ⊤ ⊥
  rw [RankPP.toll, (χ.read d).pre_top, (χ.read d).fat_bot, top_inf_eq, gap_self, sub_zero,
    ← h.view_add (hf.sub hg) hg, sub_add_cancel, (χ.read d).image_top] at e
  refine e.trans ?_
  rw [gap, inf_bot_eq, RankPP.rk_bot, sub_zero]
  exact χ.glass_rank (hf.sub hg) hd

open Filter _root_.Topology

theorem gloss_good {f : Mor X Y} (hf : L.wires.Strict f) :
    χ.gloss.GoodFn (L.panel f) := by
  refine ⟨panel_fn hf.rat, ?_, ?_⟩
  · exact χ.tangent_read.term_eq ((PPTerm.var (L.panel f)).map bip.fst) .top id
      (mem_of_superset self_mem_nhdsWithin fun _ hd => (χ.reads (le_of_lt hd)).fn hf |>.1)
  · exact χ.tangent_read.term_eq ((PPTerm.var (L.panel f)).pre bip.inr) .bot id
      (mem_of_superset self_mem_nhdsWithin fun _ hd => (χ.reads (le_of_lt hd)).fn hf |>.2)

theorem gloss_rank [L.CoreScores] {f : Mor X Y} (hf : L.wires.Strict f) :
    rk (L.unary.ran (χ.residue (L.panel f))) = L.wires.score.q χ.pt 0 f := by
  refine tendsto_nhds_unique ?_ (((L.wires.score.continuous_q hf).tendsto (χ, 0)).comp
    (tendsto_const_nhds.prodMk_nhds
      (tendsto_id'.mpr (nhdsWithin_le_nhds (s:=Set.Ioi (0 : ℝ))))))
  refine (χ.tangent_read.term_rk ((PPTerm.var (L.panel f)).map bip.snd) id).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  change rk ((χ.read d).ran ((χ.read d).sp (L.panel f))) / d = _
  rw [χ.glass_rank hf hd.le, mul_div_cancel_left₀ _ hd.ne']
  rfl

end CompactPt
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
