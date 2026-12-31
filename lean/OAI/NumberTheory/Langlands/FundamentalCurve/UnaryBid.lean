module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryOptimizerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Licensed
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.SeeSection
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.WireSys.Sub.ApproxLeft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongAt

/-! # Successful bids for unary observations -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter Tower
open scoped Ac

private theorem keeps_core {R : Arith} [R.Coherent] {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] {s : Sample P G}
    (hs : s.OptimizerLaws) {A : R.Bundle} (ha : A.Neutral) :
    A.KeepsOpt {x | s.Core A x} where
  closed := hs.closed _
  bot := hs.core_bot ha
  top := hs.core_top ha
  sup := hs.core_sup
  inf := hs.core_inf
  optimum J hJ x := by
    refine ⟨_, ?_, A.payoff_ge J x⟩
    rw [← Degree.topOpt_univ]
    exact hs.core_topOpt ⟨hs.core_bot ha, hs.core_top ha, bot_le,
      A.degree.bot.trans_ne EReal.zero_ne_bot, hJ⟩ _

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {L : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label L.K}
    [HaveTiltTrick] [LevelSourceAPI]

private theorem closed_core [LevelAttainmentAPI] [TowerCompletionAPI]
    {A : B.R.Bundle} (ha : A.Neutral) {x}
    (h : ∀ ε : ℝ, 0 < ε → ∃ D : B.R.Bundle, ∃ p : (D.tensor A).Cut,
      D.Neutral ∧ 0 < D.rank ∧ L.sample.Core (D.tensor A) p ∧
        dist ((tLeft D.gen).sub x) p < ε * D.rank) :
    L.sample.Core A x := by
  have := L.attained
  apply (L.mem_iff_core (Y := ha.inN) x).mp
  apply L.D.sub.attainClosed_of_attained
  apply WireSys.Sub.approx_of_left
  intro ε he
  obtain ⟨D,p,hd,hp,hq,err⟩ := h ε he
  have hm : B.R.wires.mass hd.inN = D.rank := Sb.rk_top _
  refine ⟨hd.inN, p, by rwa [hm], (L.mem_iff_core (Y := hd.inN ⊗ₒ ha.inN) p).mpr hq, ?_⟩
  rw [hm, B.R.wires_lcyl]
  exact err

private theorem licensed_core [OptimizationAPI] [LevelAttainmentAPI] [TowerCompletionAPI]
    (hl : L.IsTape l) (hu : t.uses = Set.univ)
    {A : B.R.Bundle} (ha : A.Neutral) :
    KernelSource.Licensed (k := l.source) (L.sample.Core A)
      (fun w _ => L.sample.Core ((t.T w).tensor A)) where
  keep w hw := keeps_core hl.source_good.optimizerLaws ((hl.tape.neutral hw.le).tensor ha)
  cyl w hw _ hx := L.sample_action.core_tLeft hx (hl.tape.neutral hw.le)
  mask w hw f := L.sample_action.core_tRight (LevelSourceAPI.core_ker hl hw.le f).1 ha
  span w _ f hf hfw := by
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    refine ⟨t.radTG p f.mass w, ?_, fun x hx => L.sample_action.core_pull hx
      ((hl.tape.neutral hf.le).tensor ha) ?_⟩
    · change Mor.pull _ (l.kernel w f) = _
      rw [hl.label.kernel_rad_pull hl.tape (show p ∈ t.uses by simp [hu]) hf.le hfw]
      exact hl.source_good.toRankLaws.ker_bot hf.le le_rfl
    · refine ⟨t.radT p f.mass w ▷ₐ A.obj, ?_⟩
      rw [Bundle.map_tensor, Bundle.map_aid]
  close x h := by
    apply closed_core ha
    intro ε he
    obtain ⟨u,hu,p,hp,d⟩ := h ε he
    refine ⟨_, p, hl.tape.neutral hu.le, ?_, hp, d⟩
    exact (hl.source_good.source.rank hu.le).symm ▸
      mul_pos hl.source_good.source.mult_pos hu

theorem unaryOptimizer
    [OptimizationAPI] [LevelAttainmentAPI] [TowerCompletionAPI]
    [KernelAPI] [FocusSlopeAPI] [DeviationAPI] [ChargeTensorAPI] [PenaltyAPI] :
    UnaryOptimizerAPI where
  attains hl hu _ _ hF A _ h v := by
    have ha := A.neutral_iff.mpr h.ambient
    have k := hl.source_good
    refine k.attains (licensed_core hl hu ha) ?_ v
    intro η hη
    refine Eventually.frequently ?_
    filter_upwards [eventually_gt_atTop 0, h.tendsto.eventually (lt_mem_nhds (neg_lt_zero.mpr hη))]
      with w hw hwidth
    have vis := (k.vision hF).law hw
    refine ⟨hw, _, inferInstance, k.focus_width hF hw, _, ?_, vis.obs h.ambient _, ?_⟩
    · exact k.optimizerLaws.core_clear (vis.tape.tensor ha) (vis.clear_retina ha _)
    · rw [add_comm]; exact (neg_lt_sub_iff_lt_add.mp hwidth).le

end OAI.NumberTheory.Langlands.FundamentalCurve
