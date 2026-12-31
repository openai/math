module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Rotor.CoreTime
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Rotor.Brush
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MatchGerm

/-!
# Core motion theorem proof
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

variable [EvalRank] [SpCylAPI]

private theorem rotor [Ambient R] [T2Space G] (h : Rotor l m) :
    CoreMotionLaws l m where
  tested _ _ hy := h.tested hy
  mul hp _ _ _ hz hz' := (h.stab hp _).mul_mem hz hz'
  zpow hp _ _ hz j := (h.stab hp _).zpow_mem hz j
  closed hp _ := h.closed hp
  pitch_exists hp e := h.pitch_exists hp e
  time hp _ _ hz := h.time hp hz
  local_iff hp _ rule _ _ := h.local_iff hp rule
  restore hp vis := h.restore hp vis
  kernel _ _ _ hz _ hw f := h.kernel hz hw f
  touches hp _ _ hit := h.touch _ hp hit

theorem motionAPI [RecoveryAPI] [KernelAPI] [SpecializationAPI] : MotionAPI where
  motion := fun setup full => rotor {
    setup := setup
    laws := setup.specializationLaws full
    sec := setup.good.sectionLaws
    action := setup.good.sample.action
    recov := RecoveryAPI.recovery setup.tape setup.label
  }
  matching := fun hv h hy hr => HasEstimate.matching hv h hy hr

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
