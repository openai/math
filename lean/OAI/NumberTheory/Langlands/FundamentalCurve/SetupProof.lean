module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Ascent
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSampleBasic
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel

/-!
# Setup at arbitrary level
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level Jet

section
variable [HaveTiltTrick] {B : Base} [B.Valid] {T : Tower B}
  {L M : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label M.K}

private lemma packet (hl : M.IsTape l) (h : L ≤ M) :
    PacketMap (projOfLE h) (l.post (projOfLE h)) l where
  surjective := projOfLE_surjective h
  packet port w f := by
    cases port with
    | tape => exact (hl.label.kernel_post hl.tape _ (projOfLE_surjective h) w f).symm
    | slot b => exact (hl.label.slotK_post hl.tape _ (projOfLE_surjective h) b w f).symm

variable [T.Valid] [SecondCountableTopology T.K] [SetupAPI] [LevelSourceAPI]

private lemma level_setup (hl : M.IsTape l) : Setup l M.sample :=
  prep_setup hl hl.separation hl.source_good (fun h _ => packet hl h)

end

public theorem JetLevelAPI.of_lie [HaveTiltTrick] [SetupAPI] [GenericAPI] [LevelSourceAPI] :
    JetLevelAPI where
  setup := level_setup
  firm hl := (prep_lie hl).2
  map hl h hp :=
    (packet hl h).jetMap (level_setup hp).genericLaws (level_setup hl).genericLaws
      (LevelSampleAPI.theta h)
      (fun core => sample_core_mono h core)
      (fun core z => (sample_act_projOfLE h core z).symm)
      (fun core _ hw => LevelSourceAPI.sections hl h hp hw core)
