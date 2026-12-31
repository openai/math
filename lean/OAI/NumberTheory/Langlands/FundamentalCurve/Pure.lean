module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveMore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiffusionTheory.DiffusionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveForm
import OAI.NumberTheory.Langlands.WaveLieBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Global
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.GlueBasic

/-! Wave no-diffusion consequences from the tape-level result (§21). -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections TimeGroup

variable [HaveLevelWave]

section

variable [DiffusionTheory] [Arith.HaveTiltTrick]

private lemma pure_jump {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G} (hm : m.IsLevel) :
    (lieWave m.retainedᶜ m.law).PureJump := by
  obtain ⟨t, l, hf, hp⟩ := hm.exists_witness
  exact DiffusionTheory.pureJump hp hf (HaveLevelWave.level hm)

theorem havePureJump_of : HavePureJump where
  level := pure_jump
  level_wave {_} _ {_} _ _ _ _ _ {m} hm := by
    let := m.toWave
    constructor
    intro f hf hs h1
    exact ((HaveLevelWave.level hm).decomp (cylTest_iff.mp hf) hs h1).2.trans
      (by rw [(pure_jump hm).diff_eq_zero f, add_zero]; rfl)

end

theorem haveNoDiffusion_of [HavePureJump] : HaveNoDiffusion where
  tower T := T.wave_glues.noDiffusion (fun _ => inferInstance)

end OAI.NumberTheory.Langlands.FundamentalCurve
