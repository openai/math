module

public import OAI.NumberTheory.Langlands.SceneAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.LevelActionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.Profile.GroupRoof
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.LieTheory.Langlands.Ops

/-! Assembling a scene from the upstream theories. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Jet

variable {B : Base} [B.R.Ambient] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}
    {L : ℝ} {t : Tape B.P L} {l : t.Label G}

variable [GenericAPI] [SlotJetAPI]

theorem beam (h : SlotSetup l m.sample) (b : BandTheory l m.sample)
    {w A} (ok : l.SlotOK w A) : Beam l m.sample w A := by
  have j := h.slotJets
  have va := j.ambient.valid.toValid
  have v := j.horiz false (by simp)
  have g := (j.all false (by simp)).gok (b.zeroGrade ok)
  have i := va.inc_zero_isIso w A
  refine ⟨h.toSetup.genericLaws, j.ambient, j.port, b, ok, i,
    (j.jet v v.toValid le_rfl).hasJet g, ?_⟩
  have vs := (j.lift v.cutExact).valid
  refine .of_seq_left ?_ i
  rw [HStage.realizeGrade, Slots.induce_inc]
  · exact (AF.map_isIso _ (vs.toValid.inc_zero_isIso w A)).seq (vs.compare_iso g.right)
  · exact (va.zero_slot w).eq_to _

variable [SetupAPI] [PacketAPI] [KernelAPI] [SingleLevelActionAPI]
    [BandAPI] [KernelDeterminationAPI] [HaveLieSpectrum] [ContactTheory]
    [BraidPrepTheory]

theorem sceneWitness [B.Valid] (hm : m.IsLevel) (f : t.Full) (p : l.Phase m) :
    BeamScene l m := by
  have s : l.Speaks m := ⟨f, _, p, Filter.Eventually.of_forall fun _ => rfl⟩
  have sec := p.jetSetup.good.sectionLaws
  have act := hm.sampleAction
  refine {
    level := hm
    setup := p.slotSetup f
    speaks := s
    contact := ContactTheory.contactLaw hm
    prep := BraidPrepTheory.braidPrep s
    fill := Profile.fillsRoofs_groupTest
    smooth_right h z := ⟨h.smooth.comp_mul_right _, Profile.hasCompactSupport _⟩
    smooth_cont h := h.smooth.continuous
    band := p.band f
    packet := p.jetSetup.packetLaws
    firm _ := p.firm
    spec := hm.structured
    det := p.determination f hm.structured
    mem {_} _ {A} hw := (act.D_mem _).mpr (sec.core_ker (A.mass_nonneg.trans hw.le) A)
    action {_} _ {A} hw z := (act.D_eval _ _).trans
      (sec.act_ker (A.mass_nonneg.trans hw.le) A z)
    beam := beam (p.slotSetup f) (p.band f)
    core {_ A} hw := sec.core_ker (A.mass_nonneg.trans hw.le) A }

theorem sceneAPI : SceneAPI where
  stage {B} _ _ {G} _ _ _ _ _ {m} hm := by
    obtain ⟨t,l,f,p⟩ := hm.exists_witness
    exact ⟨_, t, l, sceneWitness hm f p⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
