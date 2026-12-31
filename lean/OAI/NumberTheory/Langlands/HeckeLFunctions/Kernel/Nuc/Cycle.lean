module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Weight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Freq
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Frequency samples and mode characters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open Analysis.Langlands
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

open scoped Real

def warp : ℝ ≃ₜ ℝ :=
  Homeomorph.mulLeft₀ (-(2 * π)) (by simp [Real.pi_ne_zero])

lemma warp_apply (t) : warp t = -(2 * π) * t := rfl

lemma warp_symm_mul (t) : -(2 * π) * warp.symm t = t := warp.apply_symm_apply _

lemma time_cis (t : ℝ) (x : Multiplicative ℝ) :
    timeChar (-warp t) x = Energy.cis (t * x.toAdd) := by
  rw [timeChar_apply, warp_apply, Energy.cis, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

variable {K : Type} [Group K] [TopologicalSpace K]
  (ρ : UDual K)

lemma dim_pos : 0 < ρ.dim := by
  change 0 < ρ.urep.dim
  rw [← ρ.urep.dim_rep]
  exact FRep.Simple.dim_pos ρ.simple

lemma mode_warp (τ) : mode ρ (warp.symm τ) = (ρ,τ) := by rw [mode, warp_symm_mul]

lemma char_eq (t z) : char ρ t z = Energy.cis (t * Energy.x z) * ρ.char z.2 / ρ.dim := by
  rw [char, TimeMode.char_apply, Energy.x, ← time_cis]
  rfl

lemma char_shift (t u z) :
    char ρ t z = Energy.cis ((t-u) * Energy.x z) * char ρ u z := by
  rw [char_eq, char_eq, ← mul_div_assoc, ← mul_assoc]
  nth_rw 1 [show t = (t-u)+u by ring]
  rw [add_mul]
  simp [Energy.cis, AddChar.map_add_eq_mul]

lemma char_norm_le (t z) : ‖char ρ t z‖ ≤ 1 := by
  rw [char, norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast dim_pos ρ)]
  exact (mode ρ t).urep.norm_char_le _

lemma char_good (t) (hs : CylSmooth (char ρ t)) : Energy.Good (char ρ t) where
  smooth := hs
  norm_le := char_norm_le ρ t
  one := by
    unfold char
    change (mode ρ t).urep.char 1 / _ = _
    rw [(mode ρ t).urep.char_one]
    exact div_self (by exact_mod_cast (dim_pos ρ).ne')
  inv z := by
    unfold char
    rw [map_div₀, map_natCast]
    congr 1
    exact (mode ρ t).urep.char_inv _

variable [MeasurableSpace K] [Wave K]

def samples (ρ : UDual K) : Measure ℝ :=
  (ρ.dim : ℝ≥0)⁻¹ • (Wave.freq ρ).map warp.symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
