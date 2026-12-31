module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Scale
import OAI.Analysis.Langlands.AngularFourierInversion

/-!
# Spectral cost of a chord
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


def power (u : Pulse) (t : ℝ) := ‖angFT u t‖^2

@[fun_prop] lemma continuous_power (u : Pulse) : Continuous (power u) := by
  unfold power; fun_prop

lemma power_pos (u : Pulse) (t) : 0 ≤ power u t := sq_nonneg _

namespace Corona

variable (s : Corona L)

def debit (F : Score L) (i : Mode L) : ℝ≥0∞ :=
  ENNReal.ofReal ((4*π)⁻¹) * ∫⁻ t, ENNReal.ofReal (‖mark (i,t) F‖^2) ∂s.M i

lemma Q_debit (F) : s.Q F = ∑' i, s.debit F i := by
  rw [Q,scale,ENNReal.tsum_prod']
  apply tsum_congr; intro i
  rw [debit,(s.pure i).lintegral, ← ENNReal.tsum_mul_left]
  apply tsum_congr; intro t
  rw [atom_diag, sample_eq, m, cmass,div_eq_inv_mul,mul_assoc,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul measureReal_nonneg,
    measureReal_def,ENNReal.ofReal_toReal isCompact_singleton.measure_lt_top.ne]

def tariff (u : Pulse) (i : Mode L) : ℝ≥0∞ :=
  ENNReal.ofReal ((4*π)⁻¹) * ∫⁻ t, ENNReal.ofReal (power u t) ∂s.M i

lemma Q_chord (u : Pulse) (f : Frame L) :
    s.Q (chord u f) = ∑' i, s.tariff u i * ENNReal.ofReal (‖i.facet f‖^2) := by
  rw [s.Q_debit]
  apply tsum_congr
  intro i
  simp only [debit,mark_chord,norm_smul,mul_pow, show ∀ t, ‖angFT u t‖^2 = power u t from fun _ => rfl,
    ENNReal.ofReal_mul (power_pos u _)]
  rw [lintegral_mul_const,tariff,mul_assoc]
  fun_prop

lemma Q_scalar (u : Pulse) :
    s.Q (chord u Mode.scalar.e) = s.tariff u .scalar := by
  rw [Q_chord,tsum_eq_single .scalar,Mode.facet_e,Mode.norm_e_sq,Mode.peak,
    ENNReal.ofReal_one,mul_one]
  intro i hi
  have h := Mode.facet_ne i hi Mode.scalar.e
  rw [Mode.facet_e] at h
  simp [h]

lemma tariff_eq {u : Pulse} {i : Mode L} (h : Integrable (power u) (s.M i)) :
    s.tariff u i = ENNReal.ofReal ((∫ t, power u t ∂s.M i) / (4*π)) := by
  rw [tariff, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall (power_pos u))]

lemma tariff_iff (u : Pulse) (i : Mode L) :
    s.tariff u i ≠ ∞ ↔ Integrable (power u) (s.M i) := by
  constructor
  · intro h
    refine ⟨(continuous_power u).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (power_pos u))]
    refine lt_top_iff_ne_top.mpr fun e => h ?_
    rw [tariff,e,ENNReal.mul_top (by positivity)]
  · intro h
    rw [s.tariff_eq h]; exact ENNReal.ofReal_ne_top

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
