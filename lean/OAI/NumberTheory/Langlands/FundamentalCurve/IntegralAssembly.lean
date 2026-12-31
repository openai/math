module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveIntegral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.VolumeGeometryAPI
public import OAI.NumberTheory.Langlands.WaveSpectrum
public import OAI.NumberTheory.Langlands.LevelSetupAPI
public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.PortAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.Inflation

/-!
# Integrality at Lie levels, hence for the tower
-/

public section

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve

open ArithmeticIntersections _root_.MeasureTheory MatrixVolume

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {R : Arith} {P : PrimePlaces R}

lemma freq_level_eq [HaveLevelWave] (m : PrimeMotion P G)
    (h : WaveSpectrum (modeMeasure m.retainedᶜ m.law)) (p : TimeMode G) :
    letI := m.toWave
    Wave.freq p.1 {p.2} = ENNReal.ofReal (p.predicted (modeMeasure m.retainedᶜ m.law)) := by
  have := h.locallyFinite p.1
  rw [HaveLevelWave.freq_level, modeZ, Measure.smul_apply, TimeMode.predicted,
    ENNReal.ofReal_mul (by positivity), measureReal_def,
    ENNReal.ofReal_toReal (measure_singleton_lt_top.ne)]
  rfl

lemma integral_level [R.Ambient] [HaveTapeTransfer] [ModesTheory.{0}] [KernelAPI]
    [VolumeGeometry] [IntegralityTheorem] [HaveLevelWave] [ExactWavesTheory.{0}]
    {m : PrimeMotion P G} (hm : m.IsLevel)
    (good : ∀ {L : ℝ} {t : Tape P L} {l : t.Label G}, l.Phase m → l.source.Good m.sample 1) :
    @Wave.Integral G _ _ _ m.toWave := by
  obtain ⟨t,l,_,phase⟩ := hm.exists_witness
  let T : VTape R G := ⟨l.source,m.sample⟩
  have v : VolumeInput (modeMeasure m.retainedᶜ m.law) :=
    VTape.volumeInput (t := T) (good phase) phase.mode_height
  let := m.toWave
  have w := ExactWavesTheory.of_spectrum hm.spectrum
  constructor
  intro ρ x
  obtain ⟨n,h⟩ := w.predicted_nat v (ρ,x)
  refine ⟨n,?_⟩
  have e := freq_level_eq m (waveSpectrum hm.spectrum) (ρ,x)
  rw [h, ENNReal.ofReal_natCast] at e
  exact e

lemma integral_tower [HaveWave] {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    (h : ∀ q : LieQuotient T.K, Wave.Integral q.G) :
    Wave.Integral T.K := by
  constructor
  intro ρ x
  let q := ρ.urep.lieQuotient
  have hk (k) (he : q.proj k = 1) : ρ.ρ k = 1 := by
    have hk := (q.proj_eq_one k).mp he
    change k ∈ ρ.urep.lieQuotient.kernel at hk
    rw [URep.kernel_lieQuotient] at hk
    exact hk
  let p : TimeMode T.K := (ρ,x)
  obtain ⟨r,e⟩ := p.exists_inflate_of_ker _ q.proj_surjective hk
  rw [← show r.1.comp q.proj q.proj_surjective = ρ from congrArg Prod.fst e,
    (Tower.push q).freq_eq _ r.1 (r.1.char_comp _ _)]
  exact (h q).exists_nat _ _

theorem haveIntegral [HaveTapeTransfer] [ModesTheory.{0}] [KernelAPI]
    [VolumeGeometry] [IntegralityTheorem] [HaveWave] [ExactWavesTheory.{0}]
    [LevelSetupAPI] [SetupPricesAPI] [Jet.SetupAPI] :
    HaveIntegral := by
  have hm {B : Base} [B.Valid] {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
      [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G} (h : m.IsLevel) :
      @Wave.Integral G _ _ _ m.toWave := by
    obtain ⟨_,_,ph⟩ := h.exists_unitPhase
    have := ph.prices.ambient
    exact integral_level h fun p => p.jetSetup.good
  exact
    { motion := hm
      integral := fun T _ => integral_tower T fun q => hm (Tower.Valid.level q) }

end FundamentalCurve
end OAI.NumberTheory.Langlands
