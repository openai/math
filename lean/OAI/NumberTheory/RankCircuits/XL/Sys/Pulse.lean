module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

variable {G R M : Type} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
  (U : G →* End R M) (χ : G →* R)

def pulse (g : G) : End R M := U g + χ g • U g⁻¹

lemma pulse_apply (g : G) (x : M) : pulse U χ g x = U g x + χ g • U g⁻¹ x := rfl

lemma pulse_one : pulse U χ 1 = 1 + 1 := by simp [pulse]

lemma pulse_commutes {f : End R M} (hf : ∀ g, Commute f (U g)) (g) :
    Commute f (pulse U χ g) :=
  (hf g).add_right ((hf _).smul_right _)

/-- Central pulses. -/
def Ringing : Prop := ∀ g k, Commute (pulse U χ g) (U k)

/-- Detection by additive commutators. -/
def Awake : Prop := ∀ x, (∀ g k, U g (U k x) = U k (U g x)) → x = 0

variable {U χ}

lemma Ringing.comm (h : Ringing U χ) (g k) : Commute (pulse U χ g) (pulse U χ k) :=
  pulse_commutes _ _ (h g) _

lemma Ringing.move (h : Ringing U χ) (g k) (x) :
    pulse U χ g (U k x) = U k (pulse U χ g x) := DFunLike.congr_fun (h _ _).eq x

lemma Ringing.mul (h : Ringing U χ) (g k) :
    pulse U χ g * pulse U χ k = pulse U χ (g*k) + χ k • pulse U χ (g*k⁻¹) := by
  rw [pulse, add_mul, smul_mul_assoc, ← (h k g⁻¹).eq]
  have e : χ k * χ (g*k⁻¹) = χ g := by
    rw [map_mul, mul_left_comm, ← map_mul, mul_inv_cancel, map_one, mul_one]
  simp only [pulse, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, e]
  simp only [map_mul, mul_inv_rev, inv_inv]
  module

/-- Left-invariance in trace forces actual invariance. -/
lemma Ringing.fixed (h : Ringing U χ) (ha : Awake U) {x : M} {s : G}
    (hx : ∀ g, pulse U χ (s*g) x = pulse U χ g x) :
    U s x = x := by
  let N := U s - 1
  have H₀ (y : M) (hy : ∀ g, pulse U χ (s*g) y = pulse U χ g y)
      (g : G) : N (U g y) = χ g • U g⁻¹ (N y) := by
    have e := hy 1
    rw [mul_one, pulse_apply, pulse_one] at e
    change _ = y + y at e
    have d : N y = y - χ s • U s⁻¹ y := by
      change U s y - y = _
      linear_combination (norm := module) e
    rw [d, map_sub, map_smul]
    have e' := hy g
    rw [pulse_apply, pulse_apply, mul_inv_rev, map_mul, map_mul, map_mul,
      End.mul_apply, End.mul_apply] at e'
    change U s (U g y) - U g y = _
    linear_combination (norm := module) e'

  refine sub_eq_zero.mp (ha (N x) fun g k => ?_)
  have Hk : ∀ r, pulse U χ (s*r) (U k⁻¹ x) = pulse U χ r (U k⁻¹ x) := by
    intro; rw [h.move, h.move, hx]
  refine (((Group.isUnit (g⁻¹ * k⁻¹)).map χ).smul_left_cancel).mp ?_
  have e := H₀ x hx (g⁻¹*k⁻¹)
  rw [map_mul, End.mul_apply, H₀ _ Hk, H₀ x hx, map_smul,
    smul_smul, ← map_mul, mul_inv_rev, inv_inv, inv_inv, map_mul (f := U)] at e
  exact e

/-- A scalar-action law on the orbit also respects determinant. -/
lemma Ringing.scalar (h : Ringing U χ) (ha : Awake U) {x : M} {f : G} {a : R}
    (hx : ∀ g, U f (U g x) = a • U g x) :
    (a^2 - χ f) • x = 0 := by
  have H₀ (g) (y) (hy : ∀ k, U f (U k y) = a • U k y) :
      a • pulse U χ (f*g) y - χ f • pulse U χ g y =
      (a^2 - χ f) • U g y := by
    have e : y = a • U f⁻¹ y := by
      rw [← hy, ← End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    simp only [pulse_apply, map_mul, mul_inv_rev, End.mul_apply, hy]
    have e' := congrArg (U g⁻¹) e
    rw [map_smul] at e'
    linear_combination (norm := module) (-(χ f * χ g)) • e'
  refine ha _ (fun g k => ?_)
  have hy : ∀ l, U f (U l (U k x)) = a • U l (U k x) := by
    intro l
    rw [← End.mul_apply (U l), ← map_mul, hx]
  rw [map_smul, map_smul, ← H₀ _ _ hy, h.move, h.move]
  rw [map_smul (U g), ← H₀ _ _ hx, map_sub, map_smul, map_smul]

lemma awake_of_commutator (g k : G) {w : G}
    (hw : w = g * k * g⁻¹ * k⁻¹) (hc : χ w = 1)
    (hv : ∀ x, pulse U χ w x = x + x → x = 0) : Awake U := by
  intro x hx
  have e : U w x = x := by
    rw [hw]
    simp only [map_mul, End.mul_apply]
    rw [hx g⁻¹ k⁻¹, ← End.mul_apply (U k), ← map_mul,
      mul_inv_cancel, map_one, End.one_apply]
    rw [← End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have e' : U w⁻¹ x = x := by
    nth_rw 1 [← e]
    rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  apply hv
  rw [pulse_apply, e, e', hc, one_smul]
