module

import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
public import OAI.NumberTheory.Langlands.FundamentalCurve.CampShell
public import OAI.NumberTheory.Langlands.PointBand
public import OAI.NumberTheory.Langlands.FundamentalCurve.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.Splits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.Tactic.Linarith

/-!
# Weather

Gather jet and horizontal machinery in a context. Application to the basic
action (all translates visible) for bands and shells.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter Topology

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {l : t.Label G} {s : Sample P G} {W : WireClass R}

open WireSys


structure Weather (l : t.Label G) (s : Sample P G) : Prop extends SlotSetup l s where
  firm : ∀ f, l.Regular f → Jet.Firm l f
  opt : s.OptimizerLaws
  sec : (Jet.jetSource l).SectionLaws s
  degree : Jet.ExtendedDegreeLaws l s
  theory {W : WireClass R} : W.HasTape t → SlotJetTheory W l s
  body (W : WireClass R) {U} : U.Regular → W.Body U
  rotate (W : WireClass R) {H : Type} [Group H] [TopologicalSpace H]
    (E : R.wires.SubRightAct (TimeGroup H)) :
    E.sub.Regular → E.ScalesDegree → E.IsContinuous → W.Spin E

theorem SlotSetup.weather [T2Space G] [SecondCountableTopology G] [KernelAPI] [OptimizationAPI] [Jet.ExtendedDegreeAPI] [SlotJetAPI]
    [ResolutionAPI false] [RegularResolutionAPI] [BasedTestAPI] [BasedLiftAPI false]
    (h : SlotSetup l s) (firm : ∀ f, l.Regular f → Jet.Firm l f) :
    Weather l s :=
  ⟨h,firm,h.good.optimizerLaws,h.good.sectionLaws,h.extendedDegreeLaws h.full,h.slotJetsOn,
   fun W _ => W.body _, fun W => W.spin⟩

namespace Weather

open Langlands

variable (h : Weather l s)
include h

theorem camp (tape : W.HasTape t) {U} (reg : U.Regular) (le : U ≤ s.D.sub) :
    Camp W U l s :=
  let b := h.body W reg
  let th := h.theory tape
  let hx := th.subsystem (by simp) b.valid le
  ⟨b,reg,⟨th.exactJet hx hx.toValid, ⟨h.degree, th.ambient,h.toSlotSetup,h.covered⟩,hx,tape⟩,h.sec⟩

theorem base (tape : W.HasTape t) : Camp W s.D.sub l s :=
  h.camp tape h.opt.D_regular le_rfl

theorem here : Camp .all s.D.sub l s := h.base h.hasTape

theorem spin (W : WireClass R) : W.Spin s.D :=
  h.rotate W s.D h.opt.D_regular h.opt.D_scales h.opt.D_continuous

theorem turns (z) : Turns s s.D z {z} :=
  ⟨Set.finite_singleton _, by rintro _ rfl X p _; exact (h.opt.D_eval _ p).symm⟩


variable {w : ℝ} {a b : Profile G}

theorem ok (tape : W.HasTape t) (ok : l.SlotOK w a) :
    ((W.deck s.D.sub).slots l).OK w a :=
  ⟨ok,(h.theory tape).all false (by simp) a⟩

theorem grade (tape : W.HasTape t) (ok : l.slots.GOK w a b) :
    ((W.deck s.D.sub).slots l).GOK w a b :=
  ⟨h.ok tape ok.left,h.ok tape ok.right,ok.le⟩

theorem lit (tape : W.HasTape t) (ok : l.slots.GOK w a b)
    (x : W.space s.D.sub) :
    Lit l s w a b x (translates (h.spin W).act (tsupport (b-a)) x) := by
  have e : ((W.deck s.D.sub).slots l).OK w = l.SlotOK w :=
    funext fun _ => propext ⟨HStage.slotOK_ambient _ _, h.ok tape⟩
  refine lit_standard ?_ (h.grade tape ok) (fun z hz => ⟨_,⟨z,hz,rfl⟩,
    (h.turns z).sighting (h.spin W) x⟩)
  rw [e]
  exact h.slot_splits h.firm w

open _root_.MeasureTheory Langlands.TimeGroup

variable [T2Space G] [SecondCountableTopology G]

theorem small (w : ℝ) (U : Set (TimeGroup G)) (hu : U ∈ 𝓝 1) (k : ℝ) (hk : 0 < k) :
    ∃ b, l.SlotOK w b ∧ 0 < b.mass ∧ tsupport b ⊆ U ∧ b.Thin U k 1 := by
  have p := h.tape.pos
  let B : Box L := ⟨⟨-L/2,L/2,by linarith,by linarith⟩,k,hk⟩
  have hw : {z : TimeGroup G | B.profile z = k} ∈ 𝓝 1 := by
    have t : Continuous (fun z : TimeGroup G => z.1.toAdd) := continuous_fst.toAdd
    filter_upwards [t.continuousAt.preimage_mem_nhds (x := 1)
      (Ioc_mem_nhds (a := -L/2) (b := L/2) (by change _ < (0:ℝ); linarith)
        (by change (0:ℝ) < _; linarith))] with z hz
    rw [Box.profile,Box.bar,Profile.coe_bar,Set.indicator_of_mem]
    · exact max_eq_left hk.le
    · exact ⟨hz, trivial⟩
  obtain ⟨V,v,c,sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hu hw)
  obtain ⟨b,⟨r,d⟩,s,le,e⟩ := h.separation.clip p v hk
  refine ⟨b, ⟨h.firm _ r, .inr ⟨B,?_⟩⟩, ?_,
    (closure_minimal s c).trans (fun _ hy => (sub hy).1),
    Profile.thin_one.mpr ⟨fun _ hz => (sub (s hz)).1,le⟩⟩
  · intro z
    by_cases n : b z = 0
    · rw [n]; exact B.profile.nonneg _
    exact (le z).trans (sub (s n)).2.ge
  · refine lt_of_le_of_ne b.mass_nonneg ?_
    intro q
    have ae := (Profile.mass_eq_zero_iff b).mp q.symm
    have nh : {z | b z ≠ 0} ∈ 𝓝 1 := e.mono (fun z hz => hz.symm ▸ hk.ne')
    exact ((kappa G).measure_pos_of_mem_nhds nh).ne' ae

variable [CampBudget] [IntervalAPI] [TotalKit R]

theorem shells (tape : W.HasTape t) : Shells (h.spin W).act := by
  refine (h.base tape).shells (h.spin W) ?_
  intro U hu V hv k hk
  obtain ⟨b,o,p,sb,t⟩ := h.small 0 _ (inter_mem hu hv) k hk
  have g := h.here.lamp.est.valid.gzero o
  refine ⟨tsupport (b-0 : Profile G), ?_, (b-0).hasCompactSupport, {1},0,b,h.turns 1,h.grade tape g,p,
    Jet.skein_singleton (t.mono Set.inter_subset_right le_rfl), h.lit tape g⟩
  rw [tsub_zero]; exact sb.trans Set.inter_subset_left

theorem band : BandTheory l s where
  mult_pos := h.here.lamp.mult_pos
  zero := h.here.lamp.est.valid.zero
  probe g := h.here.lamp.probe (h.grade h.hasTape g)
  spectator g := h.here.lamp.spectator_through (h.grade h.hasTape g)
  width g := h.here.lamp.width (h.grade h.hasTape g)
  thin X ε e := by
    obtain ⟨U,hu,k,hk,G⟩ := h.here.lamp.thin X ε e
    refine ⟨U,hu,k,hk,?_⟩
    intro _ _ _ g z t x
    rw [(h.spin .all).actPoint]
    exact G ((h.turns z).sighting (h.spin .all) x) (h.grade h.hasTape g)
      (Jet.skein_singleton t)
  supported {w a b} g p x := by
    have e : s.D.actPoint = (h.spin .all).act :=
      funext fun z => funext fun x => (h.spin .all).actPoint z x
    rw [Sample.bandSet,e]
    exact h.here.lamp.supported (h.grade h.hasTape g) p (h.lit h.hasTape g x)
  paid ok := CampBudget.paid h.here (h.here.lamp.valid.gzero (h.ok h.hasTape ok))
  small := h.small

end Weather

theorem bandAPI [KernelAPI] [OptimizationAPI] [Jet.ExtendedDegreeAPI] [SlotJetAPI]
    [ResolutionAPI false] [RegularResolutionAPI] [BasedTestAPI] [BasedLiftAPI false]
    [CampBudget] [IntervalAPI] (tk : ∀ R, TotalKit R) : BandAPI where
  band {R} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h firm :=
    letI := tk R
    (h.weather firm).band

end OAI.NumberTheory.Langlands.FundamentalCurve
