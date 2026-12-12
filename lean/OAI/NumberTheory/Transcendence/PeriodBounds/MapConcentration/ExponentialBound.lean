module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-!
# Exponential budget

A small algebra for tracking norm bounds in the concentration proof.
Bounds are expressed in integral powers of a single base, with both
positive and negative exponents.

Part of MapConcentration (map concentration). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open scoped MvPolynomialNorm
open MvPolynomial

open Real (exp)

@[expose] public section

/-- An exponential budget of the form exp(t·rate). -/
structure Budget where
  rate : ℝ
  large : 3 ≤ rate

namespace Budget

def val (B : Budget) (t : ℤ) : ℝ := exp (t * B.rate)

instance : CoeFun Budget (fun _ => ℤ → ℝ) := ⟨val⟩

variable (B : Budget)

theorem pos (t : ℤ) : 0 < B t := Real.exp_pos _

theorem strict : StrictMono B := by
  intro s t h
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (by linarith [B.large])

theorem mono : Monotone B := B.strict.monotone

@[simp] theorem zero : B 0 = 1 := by simp [val]

theorem one : B 1 = exp B.rate := by simp [val]

theorem four : 4 ≤ B 1 := by
  rw [B.one]
  linarith [B.large, Real.add_one_le_exp B.rate]

theorem two : 2 ≤ B 1 := (by norm_num : (2 : ℝ) ≤ 4).trans B.four

theorem add (s t) : B (s + t) = B s * B t := by
  simp [val, add_mul, Real.exp_add]

theorem neg (t) : B (-t) = (B t)⁻¹ := by simp [val, Real.exp_neg]

theorem half : B (-1) ≤ 1/2 := by
  rw [B.neg, one_div]
  exact inv_anti₀ (by norm_num) B.two

theorem nat (n : ℕ) : B n = (B 1)^n := by
  rw [B.one, ← Real.exp_nat_mul]
  simp only [val, Int.cast_natCast]

/-- Norm cost. -/
def OK {F : Type*} [Norm F] (t : ℤ) (x : F) : Prop := ‖x‖ ≤ B t

namespace OK

variable {F : Type*} {B} {s t : ℤ}

section
variable [Norm F] {x : F}

theorem le (h : B.OK t x) : ‖x‖ ≤ B t := h

theorem mono (h : B.OK s x) (hst : s ≤ t) : B.OK t x :=
  h.le.trans (B.mono hst)

theorem unit (hx : ‖x‖ ≤ 1) : B.OK 0 x := hx.trans_eq B.zero.symm

theorem le_one (h : B.OK 0 x) : ‖x‖ ≤ 1 := h.le.trans_eq B.zero

theorem of {G : Type*} [Norm G] {y : G} (h : B.OK s x)
    (le : ‖y‖ ≤ ‖x‖) : B.OK s y := le.trans h.le

end

section
variable [SeminormedAddCommGroup F] {x y : F}

theorem zero : B.OK s (0 : F) := (norm_zero.trans_le (B.pos s).le)

theorem neg (h : B.OK s x) : B.OK s (-x) := h.of (norm_neg _).le

theorem add (h : B.OK s x) (j : B.OK t y) : B.OK (1 + max s t) (x + y) := by
  refine (norm_add_le ..).trans <| (add_le_add
    (h.mono (le_max_left _ t)).le (j.mono (le_max_right s _)).le).trans ?_
  rw [← two_mul, B.add]
  exact mul_le_mul_of_nonneg_right B.two (B.pos _).le

theorem sub (h : B.OK s x) (j : B.OK t y) : B.OK (1 + max s t) (x - y) :=
  sub_eq_add_neg x y ▸ h.add j.neg

variable {ι : Type*} {f : ι → F}

theorem finSum (s : ℤ) {I : Finset ι} (h : (I.card : ℝ) ≤ B 1)
    (hf : ∀ i ∈ I, B.OK s (f i)) : B.OK (1 + s) (∑ i ∈ I, f i) := by
  refine (norm_sum_le_of_le _ (fun i hi => (hf i hi).le)).trans ?_
  rw [B.add, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h (B.pos _).le

theorem sum (s : ℤ) [Fintype ι] (h : (Fintype.card ι : ℝ) ≤ B 1)
    (hf : ∀ i, B.OK s (f i)) : B.OK (1 + s) (∑ i, f i) :=
  finSum s (by simpa using h) fun _ _ => hf _

end

section
variable [SeminormedCommRing F] {x y : F}

theorem mul (h : B.OK s x) (j : B.OK t y) : B.OK (s + t) (x * y) :=
  (norm_mul_le ..).trans <|
    (mul_le_mul h.le j.le (norm_nonneg _) (B.pos _).le).trans_eq (B.add ..).symm

variable {ι : Type*}

theorem C (h : B.OK s x) : B.OK s (C x : MvPolynomial ι F) := h.of (norm_C _).le

variable [NormOneClass F]

theorem one : B.OK 0 (1 : F) := unit norm_one.le

theorem X (i : ι) : B.OK 0 (X i : MvPolynomial ι F) := unit (norm_X _).le

end

theorem inv [NormedField F] {x : F} (h : B s ≤ ‖x‖) : B.OK (-s) x⁻¹ := by
  rw [OK, norm_inv, B.neg]
  exact inv_anti₀ (B.pos _) h

end OK

/-- Mild hypothesis to ensure normalizing scalars. -/
def Scalars (E : Type*) [NormedField E] : Prop :=
  ∀ t : ℤ, ∃ x : E, x ≠ 0 ∧ B (t - 1) ≤ ‖x‖ ∧ B.OK t x

variable {E : Type*} [NormedField E] {c : E}

theorem scalar (hc : 1 < ‖c‖) {r : ℝ} (hr : 0 < r) :
    ∃ x : E, x ≠ 0 ∧ ‖x‖ < r ∧ r ≤ ‖x‖ * ‖c‖ := by
  obtain ⟨x, hx, ha, hb, -⟩ := rescale_to_shell hc hr (x := (1 : E)) one_ne_zero
  rw [smul_eq_mul, mul_one] at ha hb
  exact ⟨x, hx, ha, (div_le_iff₀ (zero_lt_one.trans hc)).mp hb⟩

theorem scalars (hc : 1 < ‖c‖) (h : ‖c‖ ≤ B 1) : B.Scalars E := by
  intro t
  obtain ⟨x, hx, hxt, hl⟩ := scalar hc (B.pos t)
  refine ⟨x, hx, le_of_mul_le_mul_right ?_ (B.pos 1), hxt.le⟩
  rw [← B.add, sub_add_cancel]
  exact hl.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

end Budget

end

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
