module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Filter.Cocardinal

/-!
# Specialization at a point of the projective line

For switching logarithmic Jacobians (Main §"Interpolating logarithmic Jacobians"),
we work over an ultraproduct-type field and present rational functions by their
values (up to even cocountable equivalence). To specify behavior at a switch state
or at infinity, we only need a presentation by a quotient in a local parameter;
having the actual polynomials to hand will also be useful to estimate precisions.
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial Filter

variable {K : Type*} [Field K]

/-- Two switch states 0 and 1. -/
def state : Bool → K
  | false => 0
  | true => 1

@[simp] theorem state_false : state false = (0 : K) := rfl

@[simp] theorem state_true : state true = (1 : K) := rfl

/-- Local parameter. `none` means infinity. -/
def coord : Option K → K → K
  | some z, t => t - z
  | none, t => t⁻¹

/-- Cocountably agree with a rational function regular at `z` with value `y`.
Mainly useful when the field is uncountable. -/
def Specializes (z : Option K) (f : K → K) (y : K) : Prop :=
  ∃ p q : K[X], p.eval 0 = y ∧ q.eval 0 = 1 ∧
    ∀ᶠ t in cocountable, f t * q.eval (coord z t) = p.eval (coord z t)

namespace Specializes

variable {z : Option K} {f g : K → K} {x y : K}

private theorem injective_coord (z : Option K) : Function.Injective (coord z) := by
  cases z with
  | none => exact inv_injective
  | some z => exact fun _ _ => sub_left_inj.mp

private theorem eventually_eval_ne (p : K[X]) (hp : p.eval 0 ≠ 0) :
    ∀ᶠ t in cocountable, p.eval (coord z t) ≠ 0 := by
  have h : p ≠ 0 := by rintro rfl; simp at hp
  exact ((Polynomial.finite_setOfPred_isRoot h).preimage
    (injective_coord z).injOn).compl_mem_cocardinal

theorem congr (h : Specializes z f x) (hf : f =ᶠ[cocountable] g) :
    Specializes z g x := by
  obtain ⟨p, q, h₁, h₂, h₃⟩ := h
  refine ⟨p, q, h₁, h₂, ?_⟩
  filter_upwards [hf, h₃] with _ h h'
  rwa [← h]

theorem eventually_ne (h : Specializes z f x) (hx : x ≠ 0) :
    ∀ᶠ t in cocountable, f t ≠ 0 := by
  obtain ⟨p, q, hp, -, h⟩ := h
  filter_upwards [h, eventually_eval_ne (z := z) p (hp.trans_ne hx)] with _ h h₁
  rw [← h] at h₁
  exact left_ne_zero_of_mul h₁

theorem const (x : K) : Specializes z (fun _ => x) x :=
  ⟨C x, 1, by simp⟩

theorem id (z : K) : Specializes (some z) (fun t => t) z :=
  ⟨X + C z, 1, by simp [coord]⟩

theorem recip : Specializes none (fun t : K => t⁻¹) 0 :=
  ⟨X, 1, by simp [coord]⟩

theorem neg (h : Specializes z f x) : Specializes z (fun t => -f t) (-x) := by
  obtain ⟨p, q, h₁, h₂, h₃⟩ := h
  exact ⟨-p, q, by rw [eval_neg, h₁], h₂,
    h₃.mono (fun _ h => by rw [neg_mul, h, eval_neg])⟩

theorem add (hf : Specializes z f x) (hg : Specializes z g y) :
    Specializes z (fun t => f t + g t) (x + y) := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  obtain ⟨r, s, hr, hs, h'⟩ := hg
  refine ⟨p * s + r * q, q * s, by simp [hp, hr, hq, hs], by simp [hq, hs], ?_⟩
  filter_upwards [h, h'] with _ h h'
  rw [eval_add, eval_mul, eval_mul, eval_mul, ← h, ← h', add_mul, mul_assoc, mul_assoc,
    mul_comm (q.eval _)]

theorem sub (hf : Specializes z f x) (hg : Specializes z g y) :
    Specializes z (fun t => f t - g t) (x - y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Specializes z f x) (hg : Specializes z g y) :
    Specializes z (fun t => f t * g t) (x * y) := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  obtain ⟨r, s, hr, hs, h'⟩ := hg
  refine ⟨p * r, q * s, by simp [hp, hr], by simp [hq, hs], ?_⟩
  filter_upwards [h, h'] with _ h h'
  rw [eval_mul, eval_mul, ← h, ← h', mul_mul_mul_comm]

theorem inv (h : Specializes z f x) (hx : x ≠ 0) :
    Specializes z (fun t => (f t)⁻¹) x⁻¹ := by
  have hne := h.eventually_ne hx
  obtain ⟨p, q, hp, hq, h⟩ := h
  refine ⟨q * C x⁻¹, p * C x⁻¹, by simp [hq], by simp [hp, hx], ?_⟩
  filter_upwards [h, hne] with _ h hne
  rw [eval_mul, eval_mul, ← h, mul_assoc, inv_mul_cancel_left₀ hne]

theorem div (hf : Specializes z f x) (hg : Specializes z g y) (hy : y ≠ 0) :
    Specializes z (fun t => f t / g t) (x / y) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hy)

theorem pow (hf : Specializes z f x) (n : ℕ) : Specializes z (fun t => f t ^ n) (x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact .const _
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

end Specializes
end OAI.NumberTheory.Vojta.Unbounded.Switch
