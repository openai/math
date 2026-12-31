module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Tiles
import Mathlib.Tactic.LinearCombination

/-!
# Second differences of the Euler polynomial on a probe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ED

/-- Mixed difference, with the signs chosen so the desired probe value
is positive one sixteenth the difference at scale one for normalized data. -/
def jump (g : Bool → Bool → ℝ) : ℝ :=
  g false false - g true false + (g true true - g false true)

section

variable {M : Type} [AddCommMonoid M] {f : M → ℝ} {x y z : M} {a b : ℝ}

/-- Constant second difference along a pair of directions. -/
def Delta (f : M → ℝ) (x y : M) (a : ℝ) : Prop :=
  ∀ w, f (w+x+y) - f (w+x) - (f (w+y) - f w) = a

theorem Delta.symm (h : Delta f x y a) : Delta f y x a := by
  intro w
  rw [add_right_comm]
  linear_combination h w

theorem Delta.zero : Delta f 0 y 0 := by
  intro w
  rw [add_zero, sub_self]

theorem Delta.add (ha : Delta f x y a) (hb : Delta f z y b) :
    Delta f (x+z) y (a+b) := by
  intro w
  rw [← add_assoc]
  linear_combination ha w + hb (w+x)

theorem Delta.nsmul (h : Delta f x y a) (n : ℕ) : Delta f (n • x) y (n*a) := by
  induction n with
  | zero => simpa only [zero_smul, Nat.cast_zero, zero_mul] using Delta.zero
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact ih.add h

theorem Delta.sum {i : Type} [Fintype i] {X : i → M} {A : i → ℝ}
    (h : ∀ r, Delta f (X r) y (A r)) :
    Delta f (∑ r, X r) y (∑ r, A r) := by
  classical
  induction (Finset.univ : Finset i) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Delta.zero
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr]
    exact (h r).add ih

theorem Delta.jump {X Y : Bool → M} {C : Bool → Bool → ℝ}
    (h : ∀ s t, Delta f (X s) (Y t) (C s t)) :
    jump (fun s t => f (Y t + X s)) = jump C := by
  have e s t : f (Y t + X s) = C s t + f (Y t) + f (X s) - f 0 := by
    have g := (h s t).symm 0
    simp only [zero_add] at g
    linear_combination g
  simp only [Jet.jump]
  simp_rw [e]
  ring

end

variable {d : ℕ} {f : Width (Spread d) → ℝ} {β : Dial → Bool → Fin d → ℝ}

/-- Polarization at the probe pairs. -/
def Crossings (f : Width (Spread d) → ℝ) (β : Dial → Bool → Fin d → ℝ) : Prop :=
  ∀ p : Dial, ∃ h : Bool → Bool → Fin d → ℝ,
    (∀ s t r, Delta f (Width.sq (slip s r)) (Width.sq (pin p d t)) (h s t r)) ∧
    ∀ s r, h s false r - h s true r = 4 * β p s r

def signed (β : Bool → Fin d → ℝ) : ℝ :=
  ∑ r, β false r - ∑ r, β true r

theorem Crossings.formula (h : Crossings f β) (p : Dial) (n : ℕ) :
    jump (fun s t => f (scale n (sheet p d s t))) = 16 * (n : ℝ)^4 * signed (β p) := by
  obtain ⟨c, hc, e⟩ := h p
  have hd s t r : Delta f (n^2 • twice (slip s r)) (n^2 • twice (pin p d t))
      (4 * (n : ℝ)^4 * c s t r) := by
    have hd' := ((hc s t r).nsmul (n^2*2)).symm.nsmul (n^2*2)
    rw [mul_smul, mul_smul] at hd'
    unfold twice
    rw [two_smul, two_smul]
    simp only [two_smul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hd'
    convert hd'.symm using 1
    ring
  have hj := Delta.jump (fun s t => Delta.sum (hd s t))
  simp_rw [sheet, scale_eq, smul_add, Finset.smul_sum]
  rw [hj]
  simp_rw [← Finset.mul_sum]
  unfold jump signed
  have ee s : ∑ r, c s false r - ∑ r, c s true r = 4 * ∑ r, β p s r := by
    simp_rw [← Finset.sum_sub_distrib, e, Finset.mul_sum]
  linear_combination 4 * (n : ℝ)^4 * ee false - 4 * (n : ℝ)^4 * ee true

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
