module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SectionQuotient

public import OAI.NumberTheory.Langlands.Profile.Pull

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSampleBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI
public import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.LabelLift

/-!
# The kernel-source laws at full level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

namespace Level

variable [LevelSampleAPI] [HaveTapeSource]
variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
variable {r : ℝ} {t : Tape B.P r}

omit [LevelSampleAPI] [B.Valid] [SecondCountableTopology T.K] in
private theorem lie_laws' [LengthComplete B.R.G] {q : LieQuotient T.K} {l : t.Label q.G}
    (hl : (lie q).IsTape l) :
    l.Separation ∧ l.source.Laws (lie q).sample 1 := by
  obtain ⟨m,hm,hp,hph⟩ := hl.compatible
  exact ⟨hph.separation, (hp.sameGerms hm).laws hph.source_good.toLaws⟩

theorem source_laws [GermSpecAPI] (hp : B.P.Valid)
    (hd : Dense {f : Profile T.K | ∃ q : LieQuotient T.K, ∃ g, Profile.pull g q.proj = f})
    {L : T.Level} {l : t.Label L.K} (hl : L.IsTape l) :
    l.Separation ∧ l.source.Laws L.sample 1 := by
  cases L with
  | lie q => exact lie_laws' hl
  | full =>
    refine ⟨Tape.Label.separation_lift hl.label hl.tape (fun q => (lie_laws' (hl.lie q)).1), ?_⟩
    refine KernelSource.laws_lift (fun γ _ => ⟨_,hp,Filter.Eventually.of_forall
        (fun _ => Set.mem_univ _)⟩) hd
      (fun w hw => (hl.label.kernel_laws hl.tape hw).continuous)
      (fun w hw => (hl.label.kernel_laws hl.tape hw).sup) ?_
    intro q
    rw [← hl.label.source_post hl.tape q.proj q.proj_surjective]
    exact ⟨_, projects (lie q).le_full, (lie_laws' (hl.lie q)).2⟩

end Level
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Tower Arith

theorem levelSourceAPI [LevelSampleAPI] [HaveTapeSource] [GermSpecAPI] [KernelAPI]
    [∀ (B : Base) [B.Valid], Ambient B.R]
    (hp : ∀ (B : Base) [B.Valid], B.P.Valid)
    (hd : ∀ {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K],
      Dense {f : Profile T.K | ∃ q : LieQuotient T.K, ∃ g, Profile.pull g q.proj = f}) :
    LevelSourceAPI := by
  have valid {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
      (L : T.Level) : L.sample.Valid 1 :=
    ⟨L.horizon, (hp B).mono (Set.subset_univ _)⟩
  have good {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
      {r : ℝ} {t : Tape B.P r} {L : T.Level} {l : t.Label L.K} (hl : L.IsTape l) :
      l.source.Good L.sample 1 :=
    ⟨(Level.source_laws (hp B) hd hl).2, valid L⟩
  refine {
    sample_valid := valid
    sample_action := fun L => (valid L).action
    sep := fun hl => (Level.source_laws (hp _) hd hl).1
    good := good
    core_ker := fun hl _ hw f =>
      ⟨(good hl).sectionLaws.core_ker hw f, (good hl).sectionLaws.act_ker hw f⟩
    sections := ?_
  }
  intro B _ T _ _ r t L M l hl h hl' w hw A X hx
  have e := hl.label.source_post hl.tape _ (Level.projOfLE_surjective h)
  have hb := (good hl').sectionLaws
  rw [e] at hb
  refine Eq.trans ?_ (KernelSource.sections_coarsen (good hl).toRankLaws hw
    (Level.projects h) (valid M).action (good hl).sectionLaws hb hx)
  apply eq_of_heq
  have aux {k k' : KernelSource B.R L.K} (h : k = k') :
      HEq (k.sections L.sample w A X) (k'.sections L.sample w A X) := by rw [h]
  exact aux e

end OAI.NumberTheory.Langlands.FundamentalCurve
