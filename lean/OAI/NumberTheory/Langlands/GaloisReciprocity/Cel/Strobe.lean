module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Swell
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PulseStar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ShortTest
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Short pulse mixed term
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


def strobe : Pulse := Pulse.mk _
  (pulseStar_shortTest.signal.map Complex.continuous_ofReal rfl)

lemma sunny_strobe : Sunny strobe := fun x => ⟨pulseStar_shortTest.nonneg x,rfl⟩

def lamp : Frame L →ₗ[ℂ] Score L where
  toFun := chord strobe
  map_add' f g := by ext p : 1; simp [chord_apply,mul_add]
  map_smul' c f := by ext p : 1; simp [chord_apply,mul_left_comm]

lemma Sunny.lamp {f : Frame L} (h : Sunny f) : Sunny (lamp f) :=
  sunny_strobe.chord h

lemma lamp_apply (f : Frame L) (p) : lamp f p = pulseStar p.1.toAdd * f p.2 := rfl

lemma lamp_mean (z : ℝ) (f : Frame L) :
    mean (twist z (lamp f)) =
      (↑(∫ x, Real.exp (z*x) * pulseStar x) : ℂ) * mean f := by
  change mean (twist z (chord strobe f)) = _
  rw [← mean_total,chord_laplace,map_smul,smul_eq_mul,laplace,
    ← integral_complex_ofReal]
  simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_exp]
  rfl

lemma bump_lamp (μ : Pair L) (q) (f g : Frame L) :
    bump μ (primeTime q) (lamp f) (lamp g) = 0 := by
  unfold bump
  refine integral_eq_zero_of_ae (ae_of_all _ fun x =>
    integral_eq_zero_of_ae (ae_of_all _ fun p => ?_))
  by_cases h : pulseStar x = 0
  · simp [lamp_apply,h]
  have k : pulseStar (x + primeTime q) = 0 := by
    by_contra k
    linarith [pulseStar_shortTest.span h k,pulseStar_shortTest.short,log_two_le_primeTime q]
  simp [lamp_apply,k]

lemma scalar_inner (f g : Frame L) :
    ⟪Mode.scalar.facet f, Mode.scalar.facet g⟫_ℂ = conj (mean f) * mean g := by
  simp only [Mode.facet_def,Mode.e,Frame.mul_white,inner_smul_left,inner_smul_right,mean_inner]
  simp [mul_comm]

lemma Oxide.cross_lamp (s : Oxide L) (f g : Frame L) :
    (s.cross (lamp f) (lamp g)).re =
      shortPole pulseStar * (⟪Mode.scalar.facet f, Mode.scalar.facet g⟫_ℂ).re := by
  rw [← Complex.re_ofReal_mul,scalar_inner]
  congr 1
  simp only [cross,needle,bump_lamp,map_zero,add_zero,mul_zero,ite_self,tsum_zero,
    sub_zero,lapPair]
  simp only [← Complex.ofReal_neg,lamp_mean, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
    shortPole,Complex.ofReal_mul,Complex.ofReal_ofNat,
    show ∀ x : ℝ, -(1/2)*x = -x/2 by intros; ring,
    show ∀ x : ℝ, 1/2*x = x/2 by intros; ring]
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
