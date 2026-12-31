module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Wave costs on profiles

P1 wave:cost. Also polarizations on disjoint pairs (for contact calculations).
-/

public section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

open _root_.MeasureTheory TimeGroup
open scoped ENNReal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

namespace Profile

variable [IsMatrixLie G] {f : Profile G}

lemma smooth_weight (hf : Smooth f) (s : ℝ) : Smooth (f.weight s) :=
  IsC.mul (smooth_time.postcomp
    (φ := fun x => Real.exp (s * x)) (by fun_prop)) hf

lemma smooth_signal (hf : Smooth f) : Smooth f.signal := smooth_weight hf _

lemma isGroupTest_signal (hf : Smooth f) : IsGroupTest f.signal :=
  ⟨smooth_signal hf, f.signal.hasCompactSupport⟩

end Profile

namespace ArithmeticIntersections

section Height

variable [IsTopologicalGroup G] [CompactSpace G]
  {H : ℝ → Profile G → ℝ≥0∞} {E : (TimeGroup G → ℝ) → ℝ≥0∞}
  {W : LieWave G} {f g : Profile G} {w : ℝ}

lemma poleCost_signal (f : Profile G) : poleCost f.signal = f.mass * f.moment := by
  unfold poleCost Profile.mass Profile.moment
  simp_rw [Profile.signal_apply]
  congr 1
  · apply integral_congr_ae
    filter_upwards with z
    rw [mul_right_comm, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul]
  · apply integral_congr_ae
    filter_upwards with z
    rw [mul_right_comm, ← Real.exp_add, add_halves]

namespace HasAffineHeight

lemma finite_iff_signal (h : HasAffineHeight H E) (hw : f.mass < w) :
    H w f ≠ ∞ ↔ E f.signal ≠ ∞ := by
  rw [h _ _ hw, energyHeight, ENNReal.add_ne_top]
  simp

lemma sub_eq_cost (h : HasAffineHeight H E) (hw : f.mass < w) (he : E f.signal ≠ ∞) :
    (H w f).toReal - w * f.moment = (E f.signal).toReal - poleCost f.signal := by
  rw [h _ _ hw, energyHeight, ENNReal.toReal_add ENNReal.ofReal_ne_top he,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hw.le) f.moment_nonneg),
    poleCost_signal]
  ring

lemma cost_of_disjoint {Ω : Measure (TimeGroup G)} (h : HasAffineHeight H E) (hw : (f + g).mass < w)
    (hef : E f.signal ≠ ∞) (heg : E g.signal ≠ ∞)
    (hd : DisjointCost E Ω f.signal g.signal) :
    H w (f + g) ≠ ∞ ∧ Integrable (corr f.signal g.signal) Ω ∧
      (H w f).toReal + (H w g).toReal - (H w (f + g)).toReal =
        ∫ z, corr f.signal g.signal z ∂Ω := by
  have he : E (f + g).signal ≠ ∞ := by
    rw [Profile.signal_add, Profile.coe_add]
    exact hd.1
  refine ⟨(h.finite_iff_signal hw).mpr he, hd.2.1, ?_⟩
  have e := h.sub_eq_cost hw he
  rw [Profile.moment_add, Profile.signal_add, Profile.coe_add, hd.2.2] at e
  rw [Profile.mass_add] at hw
  have hf : f.mass < w := (le_add_of_nonneg_right g.mass_nonneg).trans_lt hw
  have hg : g.mass < w := (le_add_of_nonneg_left f.mass_nonneg).trans_lt hw
  rw [← h.sub_eq_cost hf hef, ← h.sub_eq_cost hg heg] at e
  linear_combination -e

lemma wave_pureJump_disjoint (h : HasAffineHeight H E) (hc : HasWaveCost E W)
    (hj : W.PureJump) (hw : (f + g).mass < w) (hef : H w f ≠ ∞) (heg : H w g ≠ ∞)
    (hd : ∀ᵐ z ∂kappa G, f z * g z = 0) :
    H w (f + g) ≠ ∞ ∧ Integrable (corr f.signal g.signal) W.Ω ∧
      (H w f).toReal + (H w g).toReal - (H w (f + g)).toReal =
        ∫ z, corr f.signal g.signal z ∂W.Ω := by
  have hw' := hw
  rw [Profile.mass_add] at hw'
  have hf : f.mass < w := (le_add_of_nonneg_right g.mass_nonneg).trans_lt hw'
  have hg : g.mass < w := (le_add_of_nonneg_left f.mass_nonneg).trans_lt hw'
  rw [h.finite_iff_signal hf] at hef
  rw [h.finite_iff_signal hg] at heg
  apply h.cost_of_disjoint hw hef heg
  apply hc.pureJump_disjoint hj f.signal.isSignal g.signal.isSignal hef heg
  filter_upwards [hd] with z hz
  rw [Profile.signal_apply, Profile.signal_apply, mul_mul_mul_comm, hz, mul_zero]

end HasAffineHeight

end Height

variable [IsCompactLie G]
  {H : ℝ → Profile G → ℝ≥0∞} {E : (TimeGroup G → ℝ) → ℝ≥0∞}
  {W : LieWave G} {f g : Profile G} {w : ℝ}

/-- Height formula with wave distribution. -/
def HasWaveHeight (H : ℝ → Profile G → ℝ≥0∞) (W : LieWave G) : Prop :=
  ∀ (f : Profile G) (w), Smooth f → f.mass < w →
    H w f ≠ ∞ ∧ (H w f).toReal = w * f.moment - W.Lreal (corr f.signal f.signal) / 2

lemma HasAffineHeight.hasWaveHeight (h : HasAffineHeight H E) (hc : HasWaveCost E W) :
    HasWaveHeight H W := by
  intro f w hf hw
  have he := hc.finite (Profile.isGroupTest_signal hf)
  refine ⟨(h.finite_iff_signal hw).mpr he, ?_⟩
  linear_combination h.sub_eq_cost hw he + hc.eq (Profile.isGroupTest_signal hf)

lemma HasAffineHeight.wave_disjoint (h : HasAffineHeight H E) (hc : HasWaveCost E W)
    (hw : (f + g).mass < w) (hf : Smooth f) (hg : Smooth g)
    (hd : Disjoint (tsupport f) (tsupport g)) :
    H w (f + g) ≠ ∞ ∧ Integrable (corr f.signal g.signal) W.Ω ∧
      (H w f).toReal + (H w g).toReal - (H w (f + g)).toReal =
        ∫ z, corr f.signal g.signal z ∂W.Ω := by
  have hf' := Profile.isGroupTest_signal hf
  have hg' := Profile.isGroupTest_signal hg
  refine h.cost_of_disjoint hw (hc.finite hf') (hc.finite hg') (hc.disjoint hf' hg' ?_)
  simpa only [tsupport, Profile.support_signal] using hd

variable [ModesTheory.{u}] {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

lemma HasAffineHeight.modeEnergy (hH : HasAffineHeight H E) (hE : IsSpectralEnergy E S h) :
    HasAffineHeight H (modeEnergy S h) := by
  intro f w hw
  rw [hH _ _ hw, energyHeight, hE.eq_spectralEnergy f.signal.isSignal f.signal.nonneg]
  rfl

lemma HasAffineHeight.wave [WaveTheory.{u}] (hH : HasAffineHeight H E)
    (hE : IsSpectralEnergy E S h) :
    HasWaveHeight H (lieWave S h) :=
  (hH.modeEnergy hE).hasWaveHeight hE.spectrum.isLieWave.cost

end ArithmeticIntersections

end OAI.NumberTheory.Langlands
