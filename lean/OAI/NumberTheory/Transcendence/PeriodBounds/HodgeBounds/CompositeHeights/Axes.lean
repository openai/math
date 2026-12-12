module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Mesh
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Axis conventions for H and K

* True = horizontal (s).
* False = vertical (w). Mesh e. `pin e k` points up k units here.
* Even in H we have a ghost horizontal variable.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux HahnSeries

@[expose] public noncomputable section

-- Matches PuiseuxBounds.pair
def fuse {X : Type} (s z : X) (i : Bool) := if i then s else z

variable {X : Type}
@[simp] lemma fuse_s (s z : X) : fuse s z true = s := rfl
@[simp] lemma fuse_z (s z : X) : fuse s z false = z := rfl

def mesh (e : ℕ+) := fuse 1 e

def pin (e : ℕ+) (k : ℕ) : Bool → ℤ := fuse 0 (e.val * (k : ℤ))

def peg (e : ℕ+) : Bool → ℤ := fuse 0 (e.val : ℤ)

variable {K : Type} [CommRing K]

def w (e : ℕ+) : Puiseux Bool K := single (peg e) 1

def curve (e : ℕ+) : Polynomial K →+* Puiseux Bool K :=
  Polynomial.eval₂RingHom C (w e)

variable (e : ℕ+)

@[simp] lemma pin_s (k : ℕ) : pin e k true = 0 := rfl
@[simp] lemma pin_z (k : ℕ) : pin e k false = e.val * (k : ℤ) := rfl
@[simp] lemma pin_zero : pin e 0 = 0 := by ext ⟨⟩ <;> simp

lemma pin_add (k l : ℕ) : pin e (k + l) = pin e k + pin e l := by
  ext ⟨⟩ <;> simp [mul_add]

lemma pin_mono : Monotone (pin e) := by
  intro k l h i
  cases i
  · rw [pin_z, pin_z]
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by positivity)
  · exact le_rfl

lemma pin_nonneg (k) : 0 ≤ pin e k := by simpa using pin_mono e (Nat.zero_le k)

lemma pin_eq_smul (k : ℕ) : pin e k = k • peg e := by
  ext ⟨⟩ <;> simp [peg, mul_comm]

lemma depth_mesh (h) (i) :
    depth (mesh e) h i =
      h true * i true + h false * ((i false : ℝ) / e.val) := by
  simp [depth, mesh]
  ring

@[simp] lemma depth_pin (h) (k) :
    depth (mesh e) h (pin e k) = h false * k := by
  simp [depth_mesh, mul_div_cancel_left₀ _ (show (e.val : ℝ) ≠ 0 by positivity)]

lemma w_pow (k : ℕ) : (w e : Puiseux Bool K)^k = single (pin e k) 1 := by
  rw [w, single_pow, pin_eq_smul, one_pow]

@[simp] lemma curve_X : curve e (Polynomial.X : Polynomial K) = w e := by simp [curve]

@[simp] lemma curve_C (x : K) : curve e (Polynomial.C x) = C x := by simp [curve]

lemma curve_sum (p : Polynomial K) :
    curve e p = ∑ i ∈ p.support, single (pin e i) (p.coeff i) := by
  simp [curve, Polynomial.eval₂, Polynomial.sum, C_apply, w_pow, single_mul_single]

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
