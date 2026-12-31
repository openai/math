module

public import OAI.NumberTheory.Langlands.WaveTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
import OAI.NumberTheory.Langlands.WaveLieBasic
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.NumberTheory.Langlands.DistributionMap
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeZ
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.PoleCoeff
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# All wave laws at Lie levels
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Function _root_.MeasureTheory ArithmeticIntersections TimeGroup
open scoped ComplexConjugate ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

theorem freq_ofLie (W : LieWave G) (Z : UDual G → Measure ℝ) (ρ : UDual G) :
    @freq G _ _ _ (ofLie W Z) ρ = Z ρ :=
  UDual.char_injective.extend_apply Z 0 ρ

variable [IsCompactLie G] [BorelSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {W : LieWave G}

theorem laws_ofLie (hw : IsLieWave S h W) :
    @Laws G _ _ _ (ofLie W (modeZ S h)) := by
  let := ofLie W (modeZ S h)
  exact {
    basic := hw.wave_basic
    nonneg hf := hw.re_nonneg (cylTest_iff.mp hf)
    marginal := hw.marginal
    distribution q := hw.toIsCentralDistribution.map (map q.proj) (isProperMap_map _)
      (map_surjective q.proj_surjective)
    freq_ne_zero ρ := by rw [freq_ofLie]; exact hw.spectrum.modeZ_ne_zero _
    spectral := by
      have e : @freq G _ _ _ (ofLie W (modeZ S h)) = modeZ S h := funext (freq_ofLie _ _)
      rw [e]
      change Spectral W.L _
      refine ⟨hw.spectrum.modeZ_bound, ?_⟩
      intro ρ f hf hc
      rw [hw.char _ hf hc, modeWave_eq, poleCoeff_eq, pole_eq_laplace hf.continuous hc,
        Complex.ofReal_natCast]
    reflection ρ σ e := by
      rw [freq_ofLie, freq_ofLie, modeZ, modeZ, Measure.map_smul _ (by fun_prop), hw.spectrum.reflection ρ σ e]
      have h1 := e 1
      rw [show ρ.char 1 = ρ.dim from ρ.urep.char_one, map_natCast,
        show σ.char 1 = σ.dim from σ.urep.char_one] at h1
      rw [show ρ.dim = σ.dim by exact_mod_cast h1]
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
