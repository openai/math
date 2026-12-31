module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Effective
public import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Positive
import OAI.NumberTheory.Langlands.WeightMonodromy.WDFields.Fields
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.TateRamification
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.WDCommon

/-!
# Uniformity and reduction to effective constituents

In particular we already have the local models, thus for uniformity of good traces
we can just read off from those models.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Exact

open FRep

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
variable {F : Type} [Field F] [NumberField F]

variable {E D : IntermediateField ℚ (AlgClosure ℚ)} {a : TraceMember F}

omit [LocalWDTheory] in
private lemma enlarge (h : Compatible a E) (e : E ≤ D) : Compatible a D where
  self := h.self
  geometric := h.geometric
  match_classes := h.match_classes
  label := h.label
  labels_ht := h.labels_ht
  model v :=
    let ⟨_, m⟩ := h.model v
    ⟨_, fun hb => WDFields.enlarge_model e (m hb)⟩
  model_label := by
    intro b hb K _ _ f V hV v
    obtain ⟨_, m, mc⟩ := h.model_label hb f hV v
    refine ⟨_, WDFields.enlarge_model e m, ?_⟩
    intro c hc W hW t
    exact WDFields.enlarge_model e (mc hc hW t)

variable [GlobalWeightMonodromy]

private lemma traces (h : Compatible a E) : CompatibleWithTraces a E where
  toCompatible := h
  at_label := by
    intro b hb K _ _ f V hV
    have g := (h.label hb f hV).1
    refine ⟨fun v hv => ?_, fun v hv => ?_, simple_readout g⟩
    · have gw : (b.X.galRes f).withTate.Good v :=
        hv.prod ((good_tateLine_iff _).mpr hv.ne)
      exact gw.tensorGenerated hV
    · obtain ⟨M, hm, _⟩ := h.model_label hb f hV v
      have d : DefinedWD b.ι E (V.wd v) := ⟨M, hm⟩
      rw [← g.wd_char_frob hv]
      exact WDFields.char d.rational _

theorem reduction [ExactLocalCompatibility] [ExactComparison] [ArithmeticCriterion]
    [LabelledAPI] [WeightTheorem] [GoodPrimeConsequences] [GeoAPI] (split : SplitDegree) :
    ReductionToEffective where
  normalization a h :=
    let ⟨d, E, β, b⟩ := normalization h a.ι
    let hx := (ExactLocalCompatibility.criterion a).mp h
    ⟨hx.sameTrace, d, E, β, fun _ t => b.transfer (SameTrace.tate d t)⟩
  effective a _ _ b :=
    ⟨b.arithmetic.sameTrace, fun c t => decompose split c (b.transfer t)⟩
  uniform a h E fd := by
    obtain ⟨D, hd, c⟩ := ExactLocalCompatibility.main a h
    exact ⟨E ⊔ D, le_sup_left, inferInstance, traces (enlarge c le_sup_right)⟩
  rational a h _ f := ExactComparison.rational h a.ok.semisimple f

end OAI.NumberTheory.Langlands.WeightMonodromy.Exact
