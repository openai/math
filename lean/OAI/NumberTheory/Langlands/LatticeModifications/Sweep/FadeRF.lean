module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Fade
public import OAI.NumberTheory.Langlands.Probe.RFAPI.ProbeRF
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.RankEcho
import OAI.NumberTheory.Langlands.FareUtil

/-!
# Fade via Probe RF
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open Langlands

open Langlands.DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Langlands.Probe _root_.Filter Topology

lemma fade_tendsto (x : ℚ) :
    Tendsto (fun n => (fade x n : ℂ)) atTop (𝓝[Price.uhp] (-↑x)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (fade x n).im_pos⟩
  have t : Tendsto (fun n : ℕ => 1 / (n+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := (t.ofReal.mul_const Complex.I).const_add (-↑x)
  rw [Complex.ofReal_zero,zero_mul,add_zero] at this
  refine this.congr fun n => ?_
  change _ = Complex.mk _ _
  generalize 1 / (n + 1 : ℝ) = r
  apply Complex.ext <;> simp

theorem fadeAPI [PricingAPI] [RFAPI] : FadeAPI where
  limitMiss {C} st R {d} _ _ f x p := by
    refine tendsto_miss (F := tap d C x) (p := fun n => R.sound d (fade x n)) (q := R.P) ?_ ?_ f p
    · exact ((Probe.model (one d) ⟨R.P,R.full⟩).exact _)
    · exact fun b v => ((RFAPI.limit d ⟨R.P,R.full⟩ x v).comp (fade_tendsto x)).fare_r b

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
