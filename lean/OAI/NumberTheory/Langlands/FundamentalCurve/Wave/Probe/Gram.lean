module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Probe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.SpectralTime
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Spectral side of the finiteness argument

For two irreducibles of equal dimension, bound the spectral errors on an
untranslated probe in terms of single-character costs. Obtain a lower bound on
the translated Gram gap.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Probe

open Analysis.Langlands

open _root_.MeasureTheory TimeGroup
open scoped ComplexConjugate

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]
    (b : Probe) (ρ σ : UDual K)

variable (K) in
def scalar : ℝ := (L K fun z => b.φ z.1.toAdd).re

/-- Cost: normalized loss from the character. -/
def cost : ℝ :=
  b.scalar K - (L K fun z => b.φ z.1.toAdd * ρ.char z.2).re / ρ.dim

def gramTest (R : ℝ) (z : TimeGroup K) : ℂ :=
  b.shift R z.1.toAdd * (ρ.char z.2 * conj (σ.char z.2))

def gram (R : ℝ) : ℝ :=
  (L K (b.gramTest ρ σ R)).re

private lemma pair_re (d : ℝ) (x y : ℂ) (hx : ‖x‖ ≤ d) (hy : ‖y‖ ≤ d) :
    0 ≤ (x * conj y).re + (-2*d) * (x.re + y.re) + 3*d^2 := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have h (z : ℂ) (hz : ‖z‖ ≤ d) : z.re*z.re + z.im*z.im ≤ d^2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  nlinarith [h x hx, h y hy, sq_nonneg (x.re+y.re-2*d), sq_nonneg (x.im+y.im)]

variable [IsTopologicalGroup K] [CompactSpace K]

omit [MeasurableSpace K] [Wave K] in
lemma cylTest_gram (R : ℝ) : CylTest (b.gramTest ρ σ R) :=
  (cylTest_of_time (b.shift_smooth R) (b.shift_compact R)).mul_right
    (ρ.urep.cylSmooth_char_snd.mul σ.urep.cylSmooth_char_snd.conj)

variable [Laws K]

lemma gram_lower (h : σ.dim = ρ.dim) :
    (ρ.dim : ℝ)^2 * (b.scalar K - 2 * (b.cost ρ + b.cost σ)) ≤ b.gram ρ σ 0 := by
  let a (z : TimeGroup K) := b.φ z.1.toAdd
  let f (τ : UDual K) (z) := a z * τ.char z.2
  have ha : CylTest a := cylTest_of_time b.smooth b.compact
  have hf (τ) : CylTest (f τ) := ha.mul_right τ.urep.cylSmooth_char_snd
  have hg := b.cylTest_gram ρ σ 0
  let d : ℝ := ρ.dim
  have hf' := (hf ρ).add (hf σ)
  have h₁ := hf'.const_smul ((-2*d : ℝ) : ℂ)
  have h₂ := ha.const_smul ((3*d^2 : ℝ) : ℂ)
  have hp := Laws.nonneg ((hg.add h₁).add h₂) (by
    intro z
    have hx : ‖ρ.char z.2‖ ≤ d := ρ.urep.norm_char_le _
    have hy : ‖σ.char z.2‖ ≤ d := by
      unfold d; rw [← h]
      exact σ.urep.norm_char_le _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul, gramTest, shift_zero, f, a]
    have e (x : ℂ) : (b.φ z.1.toAdd * x).re = (b.φ z.1.toAdd).re * x.re := by
      simp [Complex.mul_re, b.real]
    rw [e, e, e]
    refine (mul_nonneg (b.nonneg z.1.toAdd) (pair_re d _ _ hx hy)).trans_eq ?_
    ring) (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gramTest, shift_zero, f, a,
        Prod.snd_one, show ρ.char 1 = ρ.dim from ρ.urep.char_one,
        show σ.char 1 = σ.dim from σ.urep.char_one, h, map_natCast, d]
      push_cast
      convert Complex.zero_re using 2
      ring)
  rw [Laws.basic.add (hg.add h₁) h₂, Laws.basic.add hg h₁,
    Laws.basic.smul _ hf', Laws.basic.add (hf ρ) (hf σ), Laws.basic.smul _ ha] at hp
  simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, d, f, a] at hp
  have hd : (ρ.dim : ℝ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  rw [← sub_nonneg]
  unfold cost scalar gram
  rw [h]
  refine hp.trans_eq ?_
  field_simp
  ring

lemma gram_shift [Decidable (ρ = σ)] (R : ℝ) :
    |(if ρ = σ then b.pole R else 0) - b.gram ρ σ R| ≤
      (if ρ = σ then b.pole 0 else 0) - b.gram ρ σ 0 := by
  let X := σ.val.dual * ρ.val
  let Z := aggregate freq X
  have hm : X.mult 1 = if ρ = σ then 1 else 0 := by
    rw [← URep.Class.mult_val]
    unfold URep.Class.mult X
    rw [URep.Class.homDim_mul_right, URep.Class.dual_dual, UDual.val_one, one_mul]
  have hc (k) : X.char k = ρ.char k * conj (σ.char k) := by
    unfold X
    rw [URep.Class.char_mul, Pi.mul_apply, URep.Class.char_dual, mul_comm]
    exact congrArg (ρ.char k * ·) (σ.urep.char_inv k)
  have e (r : ℝ) : (if ρ = σ then b.pole r else 0) - b.gram ρ σ r =
      (∫ t, angFT (b.shift r) t ∂Z).re := by
    have eq : b.gramTest ρ σ r = fun z => b.shift r z.1.toAdd * X.char z.2 := by
      funext z; rw [hc]; rfl
    rw [gram, eq, Laws.spectral.formula_class Laws.basic X
      (b.shift_smooth r) (b.shift_compact r), hm]
    split <;> simp [pole, Z]
  rw [e, e, b.shift_zero]
  exact (Complex.abs_re_le_norm _).trans (b.integral_shift_le Z R)

lemma gram_gap {C : ℝ} (hρ : b.cost ρ ≤ C) (hσ : b.cost σ ≤ C)
    (h : σ.dim = ρ.dim) (hne : ρ ≠ σ) (R : ℝ) :
    b.pole R - b.pole 0 + 2 * (ρ.dim : ℝ)^2 * (b.scalar K - 4*C) ≤
      b.gram ρ ρ R - b.gram ρ σ R := by
  classical
  have e := b.gram_shift ρ ρ R
  have f := b.gram_shift ρ σ R
  rw [ite_eq_left rfl, ite_eq_left rfl, abs_le] at e
  rw [ite_eq_right hne, ite_eq_right hne, abs_le] at f
  have g (τ : UDual K) (ht : τ.dim = ρ.dim) (hc : b.cost τ ≤ C) :
      (ρ.dim : ℝ)^2 * (b.scalar K - 4*C) ≤ b.gram ρ τ 0 := by
    refine le_trans ?_ (b.gram_lower ρ τ ht)
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  linarith only [e.2, f.1, g ρ rfl hρ, g σ h hσ]

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Probe
