module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSpectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Dense
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.LieLaws
import OAI.NumberTheory.Langlands.WaveLieBasic
import OAI.NumberTheory.Langlands.UDual.PoleComp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairSparse
import OAI.NumberTheory.Langlands.PoleCoeff
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeZ
import OAI.NumberTheory.Langlands.WaveUnique
import OAI.NumberTheory.Langlands.LambdaLemmas
import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.NumberTheory.Langlands.DistributionMap
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Level wave laws and straight transition

Use equality of trace coefficients outside the sparse set and uniqueness of
spectral pairs to identify frequencies. Deduce equality of the distributions
by Peter-Weyl type determination, then pushforward for measures by uniqueness
off 1.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Function _root_.MeasureTheory ArithmeticIntersections TimeGroup

section

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion P G}
  {H : Type} [Group H] [TopologicalSpace H] [IsCompactLie H]
  [MeasurableSpace H] [BorelSpace H] {n : PrimeMotion P H} {π : G →ₜ* H}
  (hm : m.IsLevel) (hn : n.IsLevel) (ht : m.Transition n (map π))

omit [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie H] [MeasurableSpace H] [BorelSpace H] in
lemma pole_comp (hs : Surjective π) (σ : UDual H) :
    poleCoeff (σ.comp π hs) = poleCoeff σ := by
  rw [poleCoeff_eq, poleCoeff_eq, UDual.homDim_comp]

include hm hn ht

lemma z_comp (sm : IsSpectrum m.retainedᶜ m.law) (sn : IsSpectrum n.retainedᶜ n.law)
    (hs : Surjective π) (σ : UDual H) :
    modeZ m.retainedᶜ m.law (σ.comp π hs) = modeZ n.retainedᶜ n.law σ := by
  let s := m.retained ∩ n.retained ∩ {p | ∀ e, map π (m.alpha p e) = n.alpha p e}
  have hs' : s ∈ cosparse := inter_mem (inter_mem hm.retained_mem hn.retained_mem) ht.event
  have := sm.prob
  have := sn.prob
  have hp := sm.pair (σ.comp π hs)
  rw [pole_comp] at hp
  rw [modeZ, modeZ, UDual.dim_comp]
  refine congrArg (_ • ·) (hp.measure_eq_of_cosparse (sn.pair σ)
    (fun _ _ => norm_traceCoeff_le ..) (fun _ _ => norm_traceCoeff_le ..)
    (mem_cosparse.mp hs') (fun p h h' => h h'.1.1) (fun p h h' => h h'.1.2) ?_)
  intro q hq
  have hqs : q.1 ∈ s := not_not.mp hq
  have e : (m.law q.1).map π = n.law q.1 := by
    rw [m.law_eq_map _ (hm.measurable_h _).aemeasurable,
      n.law_eq_map _ (hn.measurable_h _).aemeasurable,
      Measure.map_map (map_continuous π).measurable (hm.measurable_h _)]
    have : π ∘ m.h q.1 = n.h q.1 := funext fun x => congrArg Prod.snd (hqs.2 x)
    rw [this]
  have c : Continuous σ.char := σ.urep.continuous_char
  rw [traceCoeff_eq, traceCoeff_eq, UDual.dim_comp, ← e,
    integral_map (map_continuous π).measurable.aemeasurable
      (show Continuous (fun g => σ.char (g ^ q.2.val)) by fun_prop).aestronglyMeasurable]
  simp only [UDual.char_comp, map_pow]

lemma transition_wave [WaveTheory.{0}]
    (wm : IsLieWave m.retainedᶜ m.law (lieWave m.retainedᶜ m.law))
    (wn : IsLieWave n.retainedᶜ n.law (lieWave n.retainedᶜ n.law)) :
    Wave.Pushes m.toWave n.toWave π := by
  have hs' := hn.transition_surjective ht
  have hs : Surjective π := fun y => by
    obtain ⟨z, hz⟩ := hs' (1, y)
    exact ⟨_, congrArg Prod.snd hz⟩
  have hz := z_comp hm hn ht wm.spectrum wn.spectrum hs
  let W := lieWave m.retainedᶜ m.law
  let V := lieWave n.retainedᶜ n.law
  have e : EqOnTest (fun f => W.L (f ∘ map π)) V.L := by
    refine WaveTheory.dist_ext ?_ wn.toIsCentralDistribution ?_
    · exact wm.toIsCentralDistribution.map _ (isProperMap_map _) hs'
    intro σ f hf hc
    have hχ : (fun z : TimeGroup H => f z.1.toAdd * σ.char z.2) ∘ map π =
        fun z => f z.1.toAdd * (σ.comp π hs).char z.2 := by
      funext z; rw [UDual.char_comp]; rfl
    unfold W V
    rw [hχ, wm.char _ hf hc, wn.char _ hf hc, modeWave_eq, modeWave_eq,
      pole_comp, hz]
  let := m.toWave
  let := n.toWave
  have hΩ : mapOffOne (TimeGroup.map π) (Wave.omega G) = Wave.omega H :=
    wm.push_Ω wn.toIsWaveForm _ (isProperMap_map _) e
  refine ⟨fun hf => e (cylTest_iff.mp hf), hΩ, ?_, ?_⟩
  · rw [← lambda_mapOffOne, hΩ]
  · intro ρ σ h
    rw [UDual.eq_comp hs h]
    exact (Wave.freq_ofLie _ _ _).trans ((hz _).trans (Wave.freq_ofLie _ _ _).symm)

end

public theorem haveLevelWave_of [HaveTapeTransfer] [Arith.HaveTiltTrick]
    [ModesTheory.{0}] [WaveTheory.{0}] :
    HaveLevelWave where
  level hm := hm.spectrum.isLieWave
  laws_level hm := Wave.laws_ofLie hm.spectrum.isLieWave
  freq_level _ _ := Wave.freq_ofLie _ _ _
  transition hm hn ht := transition_wave hm hn ht hm.spectrum.isLieWave hn.spectrum.isLieWave

end OAI.NumberTheory.Langlands.FundamentalCurve
