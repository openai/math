module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Guild
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
public import OAI.NumberTheory.Langlands.MGL.Quot
public import OAI.NumberTheory.Langlands.Offset
public import OAI.NumberTheory.Langlands.Jordan
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Marked point box parameters

Paper 4, `jets:data`. We use literal representatives to test
displacements of a given order. Plaque is fixed. A later hypothesis
for an eligible footprint will in particular prevent self overlap.

A `Blot` is the footprint and weights unbundled from *both* a word and
a year. `rent` is the local rank prediction at price `j`, in test units:
we still need to multiply by the local charge factor σ.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MGL

variable {F : Type} [Field F] [NumberField F]

@[ext] structure Blot (S : FieldSetup F) where
  w : S.clock.Panel → ℝ
  mask : Jordan (Offset.Haar S.n F S.b)
  d : AutoSpace S.n F

namespace Blot

variable {S : FieldSetup F} (b : Blot S)

def jac : ℝ := ∏ i, b.w i ^ S.clock.dim i

def area : ℝ := (Offset.Haar S.n F S.b).real b.mask

def rent (j : ℝ) : ℝ :=
  b.area * j ^ S.clock.totalDim / S.clock.totalDim.factorial / b.jac

def addr (g : Offset S.n F) : AutoSpace S.n F := (Offset.adel g)⁻¹ • b.d

def trace : Set (AutoSpace S.n F) := b.addr '' b.mask

lemma area_nonneg : 0 ≤ b.area := MeasureTheory.measureReal_nonneg

lemma jac_pos (hw : ∀ i, 0 < b.w i) : 0 < b.jac :=
  Finset.prod_pos fun _ _ => pow_pos (hw _) _


lemma rent_nonneg (hw : ∀ i, 0 < b.w i) {j} (hj : 0 ≤ j) : 0 ≤ b.rent j := by
  unfold rent
  have := b.jac_pos hw
  have := b.area_nonneg
  positivity

lemma rent_mono (hw : ∀ i, 0 < b.w i) {j j'} (hj : 0 ≤ j) (h : j ≤ j') :
    b.rent j ≤ b.rent j' := by
  unfold rent
  have := b.jac_pos hw
  have := b.area_nonneg
  gcongr

lemma rent_zero (hd : S.clock.totalDim ≠ 0) : b.rent 0 = 0 := by simp [rent, hd]

lemma rent_continuous : Continuous b.rent := by unfold rent; fun_prop

lemma integral_rent (j : ℝ) :
    (∫ a in (0 : ℝ)..j, b.rent a)
    = b.area * j ^ (S.clock.totalDim+1) / (S.clock.totalDim+1).factorial / b.jac := by
  unfold rent
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, integral_pow]
  rw [Nat.factorial_succ, zero_pow (by omega), sub_zero]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
  ring

end Blot
end OAI.NumberTheory.Langlands.LatticeModifications
