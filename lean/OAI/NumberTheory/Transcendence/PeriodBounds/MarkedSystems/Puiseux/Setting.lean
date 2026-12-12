module

public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
public import Mathlib.Analysis.Complex.Periodic

/-!
# Puiseux transport of solutions

A `Setting` consists of a Laurent series arc over ℂ and a logarithmic sector
parameter `z`. Convergence in a punctured disk containing `q z` gives a
complex point by evaluation. `Puiseux.Follows` relates two points of a cover
by expansions conjugate on coefficients and summable at the given parameters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open LaurentSeries
open Function.Periodic
open scoped Real

def q (z : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * z)

lemma q_eq : q = qParam 1 := by funext; simp [q, qParam]

lemma q_ne (z : ℂ) : q z ≠ 0 := Complex.exp_ne_zero _

lemma norm_q (z : ℂ) : ‖q z‖ = Real.exp (-2 * π * z.im) := by
  rw [q_eq, norm_qParam, div_one]

lemma q_add (z w : ℂ) : q (z + w) = q z * q w := by simp [q, mul_add, Complex.exp_add]

@[simp] lemma q_one : q 1 = 1 := by simp [q, Complex.exp_two_pi_mul_I]

@[simp] lemma q_add_one (z : ℂ) : q (z + 1) = q z := by rw [q_add, q_one, mul_one]

lemma q_div_pow (z : ℂ) (e : ℕ+) : q (z / (e : ℕ)) ^ (e : ℕ) = q z := by
  have : ((e : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr e.pos.ne'
  rw [q, q, ← Complex.exp_nat_mul, ← mul_div_assoc, mul_div_cancel₀ _ this]

@[fun_prop] lemma continuous_q : Continuous q := q_eq.symm ▸ continuous_qParam

@[fun_prop] lemma differentiable_q : Differentiable ℂ q := q_eq.symm ▸ differentiable_qParam

@[ext] structure Setting (A : Type) [CommRing A] where
  float : A →+* ℂ⸨X⸩
  z : ℂ

variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B]

/-- Convergent throughout the punctured disk. -/
def Ready (f : A →+* ℂ⸨X⸩) (r : ℝ) : Prop :=
  ∀ a, Represents (f a) r (f a).sumAt

structure Setting.Reports (s : Setting A) (x : A →+* ℂ) : Prop where
  sum : ∀ a, HasSumAt (s.float a) (q s.z) (x a)
  interior : ∃ r, ‖q s.z‖ < r ∧ Ready s.float r

/-- Coefficient conjugacy, allowing independent choice of sector parameter. -/
def Conjugate (s t : Setting A) (σ : ℂ →+* ℂ) : Prop :=
  ∀ a, mapHom σ (s.float a) = t.float a

/-- Puiseux solution with denominator e. -/
def Branch [Algebra A B] (s : Setting A) (e : ℕ+) (f : B →+* ℂ⸨X⸩) : Prop :=
  ∀ a, f (algebraMap A B a) = expand e (s.float a)

/-- Matching along Puiseux expansions. Intended when `Conjugate s t σ`
and both settings report; these conditions are not bundled. -/
def Follows (s t : Setting A) (σ : ℂ →+* ℂ) [Algebra A B] (u v : B →+* ℂ) : Prop :=
  ∃ (e : ℕ+) (f : B →+* ℂ⸨X⸩), Branch s e f ∧
    (∀ b, HasSumAt (f b) (q (s.z / (e : ℕ))) (u b)) ∧
    (∀ b, HasSumAt (mapHom σ (f b)) (q (t.z / (e : ℕ))) (v b))

variable {s t : Setting A} {σ : ℂ →+* ℂ}

lemma Setting.Reports.unique {x y : A →+* ℂ} (h : s.Reports x) (k : s.Reports y) : x = y :=
  RingHom.ext fun a => (h.sum a).unique (k.sum a)

lemma Branch.map [Algebra A B] {e f} (h : Branch (B := B) s e f) (k : Conjugate s t σ) :
    Branch t e ((mapHom σ).comp f) := by
  intro a
  rw [RingHom.comp_apply, h, mapHom_expand, k]

def Setting.comp (s : Setting A) (g : A' →+* A) : Setting A' where
  float := s.float.comp g
  z := s.z

@[simp] lemma Setting.comp_z (g : A' →+* A) : (s.comp g).z = s.z := rfl

@[simp] lemma Setting.comp_float (g : A' →+* A) : (s.comp g).float = s.float.comp g := rfl

lemma Setting.Reports.comp {x} (h : s.Reports x) (g : A' →+* A) :
    (s.comp g).Reports (x.comp g) where
  sum a := h.sum (g a)
  interior := h.interior.imp fun _ hr => ⟨hr.1, fun a => hr.2 (g a)⟩

lemma Conjugate.comp (h : Conjugate s t σ) (g : A' →+* A) :
    Conjugate (s.comp g) (t.comp g) σ := fun a => h (g a)

lemma Follows.comp [Algebra A B] {B' : Type} [CommRing B'] [Algebra A' B'] {u v : B →+* ℂ}
    (h : Follows s t σ u v) (g : A' →+* A) (i : B' →+* B)
    (hi : ∀ a, i (algebraMap A' B' a) = algebraMap A B (g a)) :
    Follows (s.comp g) (t.comp g) σ (u.comp i) (v.comp i) := by
  obtain ⟨e, f, hf, l, r⟩ := h
  refine ⟨e, f.comp i, ?_, fun b => l (i b), fun b => r (i b)⟩
  intro a
  rw [RingHom.comp_apply, hi, hf]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
