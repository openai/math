module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville.Smooth
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville.Growth

/-! Fourier pairing after smooth frequency cutoff: shift rule. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} {d : ℕ}

variable {φ : 𝓢(E, ℂ)}

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Frequency phase for shift by a. -/
def phase (a : E) : smooth E :=
  ⟨fun ξ ↦ 𝐞 (inner ℝ ξ a), by
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun ξ ↦ (𝐞 (inner ℝ ξ a) : ℂ))
    simp only [Real.fourierChar_apply, real_inner_comm a]
    apply ContDiff.cexp
    refine ContDiff.mul ?_ contDiff_const
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := 2 * Real.pi)).mul
      (innerSL ℝ a).contDiff)⟩

lemma ev_phase (a ξ : E) : ev ξ (phase a) = (𝐞 (inner ℝ ξ a) : ℂ) := by rfl

private def testFun (hc : HasCompactSupport φ) (ψ : smooth E) : 𝓢(E, ℂ) :=
  hc.mul_right.toSchwartzMap ((φ.smooth _).mul (contDiff_ev ψ))

private lemma testFun_apply (hc : HasCompactSupport φ) (ψ : smooth E) (ξ : E) :
    testFun hc ψ ξ = φ ξ * ev ξ ψ := rfl

def test (hc : HasCompactSupport φ) : smooth E →ₗ[ℂ] 𝓢(E, ℂ) where
  toFun := testFun hc
  map_add' _ _ := by ext; simp [testFun_apply, mul_add]
  map_smul' _ _ := by
    ext; simp [testFun_apply, mul_left_comm]

lemma test_apply (hc : HasCompactSupport φ) (ψ : smooth E) (ξ : E) :
    test hc ψ ξ = φ ξ * ev ξ ψ := by rfl

lemma test_one (hc : HasCompactSupport φ) : test hc 1 = φ := by ext; simp [test_apply]

end

private lemma fourier_phase (hc : HasCompactSupport φ) (a : E) (ψ : smooth E) (x : E) :
    𝓕 (test hc (phase a * ψ)) (x + a) = 𝓕 (test hc ψ) x := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  congr 1
  ext ξ
  have e : 𝐞 (-inner ℝ ξ x) = 𝐞 (-inner ℝ ξ (x+a)) * 𝐞 (inner ℝ ξ a) := by
    rw [← AddChar.map_add_eq_mul, inner_add_right]
    congr 1; ring
  simp only [e, Circle.smul_def, Circle.coe_mul, test_apply, map_mul, ev_phase, smul_eq_mul]
  ring

lemma pair_phase (hf : Growth f d) (hc : HasCompactSupport φ) (t a : E) (ψ : smooth E) :
    hf.pair t (test hc (phase a * ψ)) = hf.pair (t + a) (test hc ψ) := by
  rw [Growth.pair_apply, Growth.pair_apply]
  conv_lhs => rw [← integral_add_right_eq_self _ a]
  congr 1; ext x
  rw [fourier_phase, ← add_assoc, add_right_comm t]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville
