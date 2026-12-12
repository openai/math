module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.FormalHol
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Disk holonomies for EP transport

Taylor series of dlog letters, and their actual sums
(convergence & translation results: `Disk`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
open Curves PowerSeries

variable {K L α : Type*}

section
variable [Field K] [Field L]

/-- Taylor expansion of dlog(z - t), at z = x (for x ≠ t),
identifying forms with coefficients. -/
def dlog (x t : K) : K⟦X⟧ :=
  mk fun i => -((t-x)⁻¹ ^ (i+1))

lemma coeff_dlog (x t : K) (i) :
    coeff i (dlog x t) = -((t-x)⁻¹ ^ (i+1)) :=
  coeff_mk ..

lemma dlog_mul {x t : K} (h : x ≠ t) : dlog x t * (X + C (x-t)) = 1 := by
  ext i
  rw [mul_add, map_add, coeff_mul_C, coeff_dlog, coeff_one, ← neg_sub t x, neg_mul_neg,
    pow_succ, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), mul_one]
  cases i <;> simp [coeff_dlog]

lemma map_dlog (φ : K →+* L) (x t : K) :
    map φ (dlog x t) = dlog (φ x) (φ t) := by
  ext; simp [coeff_map, coeff_dlog]

/-- Frame with initial value 1. -/
def frame (n : ℕ) (c : α → K) (x : K) : TWords K⟦X⟧ α n :=
  FormalHol.frame n (dlog x ∘ c)

lemma aug_frame (n : ℕ) (c : α → K) (x : K) :
    Series.aug (frame n c x) = 1 :=
  FormalHol.aug_frame ..

lemma map_frame (φ : K →+* L) (n : ℕ) (c : α → K) (x : K) :
    Series.map (map φ) (frame n c x) = frame n (φ ∘ c) (φ x) := by
  simp [frame, FormalHol.map_frame, Function.comp_def, map_dlog]

end

variable [NormedField K]

/-- Disk holonomy from x to y, i.e. Taylor series evaluation. -/
def disk (n : ℕ) (c : α → K) (x y : K) : TWords K α n :=
  Series.of fun l => ∑' i, coeff i (frame n c x l) * (y-x)^i

variable (n : ℕ) (c : α → K) (x y : K)

lemma disk_apply (l) :
    disk n c x y l = ∑' i, coeff i (frame n c x l) * (y-x)^i := by
  by_cases h : (Bound.fin n).Allows l.length
  · exact Series.of_apply _ h
  rw [Series.apply_long _ h, Series.apply_long _ h]
  simp

lemma aug_disk : Series.aug (disk n c x y) = 1 := by
  rw [Series.aug_apply, disk_apply, show frame n c x [] = 1 from aug_frame n c x]
  simp [coeff_one]

lemma disk_refl : disk n c x x = 1 := by
  have h : disk n c x x = Series.map constantCoeff (frame n c x) := by
    ext l hl; simp [disk_apply, zero_pow_eq]
  exact h.trans (FormalHol.constantCoeff_frame ..)

/-- Admissibility for finite-place Taylor coefficients on a disk. -/
def Safe : Prop :=
  ∀ i, 1 ≤ ‖x - c i‖

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
