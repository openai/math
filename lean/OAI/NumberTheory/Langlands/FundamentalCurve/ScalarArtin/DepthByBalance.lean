module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DepthPair
public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
public import OAI.NumberTheory.Langlands.ContactAPI
public import OAI.NumberTheory.Langlands.Prelim
public import OAI.NumberTheory.Langlands.Conj
import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin.Balance
import OAI.NumberTheory.Langlands.Profile.Pull
import OAI.NumberTheory.Langlands.Profile.ShadowBasic

/-!
# Depth testing by scalar balance
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin

open _root_.MeasureTheory ArithmeticIntersections

variable {H : Type} [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] [IsCompactLie H]

namespace Test

open Analysis.Langlands

variable {f g : Z → ℝ}

def profile (hf : Test f) : Profile G :=
  ⟨f,IsSignal.of_continuous hf.cont hf.compact,hf.nonneg⟩

theorem test (hf : Test f) : hf.profile.ContactTest :=
  ⟨hf.cont,hf.off⟩

def pull (hf : Test f) : Profile H :=
  hf.profile.pull proj

theorem support (hf : Test f) {z : TimeGroup H} (h : z ∈ tsupport hf.pull) :
    TimeGroup.map proj z ∈ tsupport f :=
  tsupport_comp_subset_preimage f (TimeGroup.map proj).continuous h

theorem pullTest (hf : Test f) : (hf.pull (H := H)).ContactTest :=
  ⟨hf.cont.comp (TimeGroup.map proj).continuous,fun h => hf.off (by simpa using hf.support h)⟩

theorem covers (hf : Test f) (hg : Test g) (h : ∀ z ∈ tsupport f, f z < g z) :
    (hg.pull (H := H)).Covers hf.pull.shadow := by
  intro p hp
  exact (hf.pull.le_of_shadow hp hf.pullTest.continuous.continuousAt).trans_lt
    (h _ (hf.support (hf.pull.fst_shadow hp)))

theorem pull_eq (hf : Test f) {x y : TimeGroup H} (h : x.1 = y.1) :
    hf.pull x = hf.pull y := congrArg f (ext h)

end Test

variable [ArtinLevelAPI] [ContactTheory] [PrelimTheory]
variable {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval]

public theorem depth_some (p) (e : (B.compact (some p)).Eval)
    {b : Profile G} (hb : b.ContactTest) :
    (B.artin F).contactDepth e b = ∫⁻ z, ENNReal.ofReal (b z) ∂(signal (some p)) := by
  exact (B.prelim.prime_depth F p e ((contactLaw (ArtinLevelAPI.level B F)).cone hb)).trans
    (by erw [sector]; rfl)

variable (hc : B.ConjLaw)
include hc

public theorem depth (v) (e : (B.compact v).Eval)
    {b : Profile G} (hb : b.ContactTest) :
    (B.artin F).contactDepth e b = ∫⁻ z, ENNReal.ofReal (b z) ∂(signal v) := by
  cases v with
  | none =>
    exact (hc.sees F e b hb).trans
      (by rw [show B.conj F e = 1 from Subsingleton.elim ..]; rfl)
  | some p => exact depth_some p e hb

variable {m : PrimeMotion B.P H} (hm : m.IsLevel)
include hm

theorem pullDepth (v) (e : (B.compact v).Eval) {f : Z → ℝ} (hf : Test f) :
    m.contactDepth e hf.pull = ENNReal.ofReal (val f v) := by
  refine Eq.trans ?_ ((depth hc v e hf.test).trans (hf.ofReal_val v).symm)
  have hv := ArtinLevelAPI.level B F
  have he : m.contactIdeal hf.pull = (B.artin F).contactIdeal hf.profile :=
    (contactLaw hm).project hv surjective_proj (transition m)
      ((contactLaw hv).cone hf.test) (by_contra fun h => hf.off (subset_closure h))
  unfold PrimeMotion.contactDepth
  rw [he]

public theorem depthPair (v) {s t} (hs : 0 < s) (hst : s < t) :
    ∃ b d, DepthPair m v s t b d := by
  obtain ⟨f,g,hf,hg,h,hl,hu,hz⟩ := balanced v hs hst
  refine ⟨hf.pull,hg.pull,hf.pullTest,hg.pullTest,hf.pull_eq,hg.pull_eq,
    hf.covers hg h, fun {w} hw e => ?_,fun w e => ?_,fun {w} hw hw' e => ?_⟩
  · rw [pullDepth hc hm,hl w hw]
  · rw [pullDepth hc hm]
    exact ENNReal.ofReal_le_ofReal (hu w)
  · rw [pullDepth hc hm,hz w hw hw',ENNReal.ofReal_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
