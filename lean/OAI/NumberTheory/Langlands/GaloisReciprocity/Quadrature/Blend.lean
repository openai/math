module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Unit-circle quadrature

For P8, rigid sparse and spacing corollaries: standalone
quadrature and capacity.

At exponents m (integer-valued), take a real weighted sum
of powers. Our main weights are strictly positive and normalized
(`Blend`), but for sharpness we may also consider arbitrary real
weights.
-/

@[expose] public section

noncomputable section

open Function
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


variable {J K : Type} [Fintype J] [Fintype K]

def pulse (w : J → ℝ) (m : J → ℤ) (z : Circle) : ℂ :=
  ∑ j, (w j : ℂ) * (z : ℂ) ^ m j

theorem pulse_inv (w : J → ℝ) (m : J → ℤ) (z : Circle) :
    pulse w m z⁻¹ = conj (pulse w m z) := by
  simp only [pulse,Circle.coe_inv_eq_conj,map_sum,map_mul,map_zpow₀,Complex.conj_ofReal]

theorem pulse_flip {w : J → ℝ} {m : J → ℤ} {x y}
    (h : pulse w m (x/y) = 0) :
    pulse w m (y/x) = 0 := by
  rw [← inv_div, pulse_inv, h, map_zero]

/-- Quadrature for one frequency in a list (assume distinct for
results about the list). -/
def Selects (w : J → ℝ) (m : J → ℤ) {I : Type} (u : I → Circle) (i : I) : Prop :=
  ∀ i', i' ≠ i → pulse w m (u i' / u i) = 0

abbrev consecutive {N : ℕ} (j : Fin N) : ℤ := j.val

theorem pulse_window {N} (w : Fin N → ℝ) (z) :
    pulse w consecutive z = ∑ j, (w j : ℂ) * (z : ℂ) ^ j.val := by
  simp only [pulse,consecutive,zpow_natCast]

structure Blend (J : Type) [Fintype J] where
  w : J → ℝ
  pos (j) : 0 < w j
  sum : ∑ j, w j = 1

namespace Blend

variable (a : Blend J)

theorem ne_zero : a.w ≠ 0 := by
  intro h
  have s := a.sum
  simp [h] at s

theorem single (j) : a.w j ≤ 1 :=
  a.sum ▸ Finset.single_le_sum (fun i _ => (a.pos i).le) (Finset.mem_univ j)

theorem pulse_one (m : J → ℤ) : pulse a.w m 1 = 1 := by
  simp [pulse, ← Complex.ofReal_sum, a.sum]

def normalize [Nonempty J] {w : J → ℝ} (h : ∀ j, 0 < w j) : Blend J where
  w j := w j / ∑ i, w i
  pos j := div_pos (h j) (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty)
  sum := by
    have hp := Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
    simp [div_eq_mul_inv, ← Finset.sum_mul, hp.ne']

variable (J) in
def uniform [Nonempty J] : Blend J :=
  normalize (w := fun _ => 1) fun _ => zero_lt_one

def pair (b : Blend K) : Blend (J × K) where
  w jk := a.w jk.1 * b.w jk.2
  pos _ := mul_pos (a.pos _) (b.pos _)
  sum := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum,b.sum,a.sum]

theorem pulse_pair (b : Blend K) (m : J → ℤ) (n : K → ℤ) (z : Circle) :
    pulse (a.pair b).w (fun jk => m jk.1 + n jk.2) z = pulse a.w m z * pulse b.w n z := by
  simp only [pulse,Fintype.sum_prod_type,pair,zpow_add₀ z.coe_ne_zero,Complex.ofReal_mul]
  rw [Finset.sum_mul_sum]
  simp only [mul_assoc,mul_left_comm]

variable [DecidableEq K]

def push {f : J → K} (hf : Surjective f) : Blend K where
  w k := ∑ j with f j = k, a.w j
  pos k := by
    obtain ⟨j,rfl⟩ := hf k
    exact Finset.sum_pos (fun i _ => a.pos i) ⟨j,by simp⟩
  sum := by rw [Finset.sum_fiberwise,a.sum]

theorem pulse_push {f : J → K} (hf : Surjective f)
    (n : K → ℤ) (z : Circle) :
    pulse (a.push hf).w n z = pulse a.w (n ∘ f) z := by
  simp only [push,pulse,Complex.ofReal_sum,Finset.sum_mul]
  conv => rhs; rw [← Finset.sum_fiberwise _ f]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j hj => ?_
  rw [← (Finset.mem_filter.mp hj).2]
  rfl

end Blend

namespace Blend
variable {r s : ℕ} (a : Blend (Fin (r+1))) (b : Blend (Fin (s+1)))

def index (r s : ℕ) (jk : Fin (r+1) × Fin (s+1)) : Fin (r+s+1) :=
  ⟨jk.1.val + jk.2.val,by omega⟩

theorem surj (r s : ℕ) : Surjective (index r s) :=
  fun i => ⟨(⟨min i.val r,by omega⟩, ⟨i.val-r,by omega⟩),
    Fin.ext (show min i.val r + (i.val-r) = i.val by omega)⟩

def convolution : Blend (Fin (r+s+1)) :=
  (a.pair b).push (surj r s)

theorem pulse_convolution (z) :
    pulse (a.convolution b).w consecutive z =
      pulse a.w consecutive z * pulse b.w consecutive z := by
  rw [convolution,pulse_push, ← pulse_pair]
  congr 1

end Blend

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
