module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PulseFT
import OAI.NumberTheory.Langlands.UnitDecay

/-!
# Rectangular scores
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


def edge (r u : ℝ) : Pulse :=
  Pulse.mk _ ((show IsSignal (pulse r u) from
    ⟨pulse_measurable .., pulse_hasCompactSupport .., ⟨_,pulse_bound r u⟩⟩).map
      Complex.continuous_ofReal rfl)

variable (r u : ℝ)

lemma edge_apply (x) : edge r u x = pulse r u x := rfl

lemma sunny_edge : Sunny (edge r u) := fun _ => ⟨pulse_nonneg ..,rfl⟩

lemma edge_power : power (edge r u) = pulsePower r u := rfl

lemma pale_edge (f : Frame L) (p) :
    pale (chord (edge r u) f) p = pulse r u p.1.toAdd * pale f p.2 := by
  rw [pale_apply,chord_apply,edge_apply,Complex.re_ofReal_mul,pale_apply]

lemma pale_white (p : TimeGroup L.G) :
    pale (chord (edge r u) Mode.scalar.e) p = pulse r u p.1.toAdd := by
  rw [pale_edge,show pale Mode.scalar.e _ = 1 from rfl,mul_one]

lemma Corona.integrable_scalar (s : Corona L) {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    Integrable (power (edge r u)) (s.M .scalar) := by
  obtain ⟨C,-,h⟩ := pulsePower_upper hr hu
  apply integrable_of_power_decay (n := 2) (C := 2*C)
    (continuous_power _).aestronglyMeasurable
    (s.scalar.growth.integrable_neg_rpow_log (by norm_num))
  intro t
  rw [Real.norm_of_nonneg (power_pos ..),edge_power]
  nlinarith [h t,pulsePower_nonneg r u t, sq_abs t,
    mul_nonneg (sq_nonneg (1-|t|)) (pulsePower_nonneg r u t)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
