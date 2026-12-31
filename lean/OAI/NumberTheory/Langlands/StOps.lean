module

public import OAI.NumberTheory.Langlands.RingFacts
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Operations on the semistable ring

Polynomial calculus for monodromy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BSt

open Polynomial

variable [PeriodRings] (p : ℕ) [Fact p.Prime]

@[simp] theorem eval_C (a : BCris p) : eval p (C a) = algebraMap _ _ a :=
  aeval_C _ _

@[simp] theorem eval_X : eval p X = z p := aeval_X _

variable [PeriodRingFacts]

/-- The polynomial presentation. -/
def equiv : (BCris p)[X] ≃ₐ[BCris p] BSt p :=
  AlgEquiv.ofBijective _ (eval_bijective p)

@[simp] theorem equiv_apply (f : (BCris p)[X]) : equiv p f = eval p f := rfl

variable {p}

/-- Algebraic induction, using the log variable. -/
@[elab_as_elim] theorem induction_on (x : BSt p) {motive : BSt p → Prop}
    (cris : ∀ a : BCris p, motive (algebraMap _ _ a))
    (z : motive (z p))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) : motive x := by
  obtain ⟨f, rfl⟩ := (eval_bijective p).surjective x
  induction f using Polynomial.induction_on with
  | C => rw [eval_C]; exact cris _
  | add _ _ h h' => rw [map_add]; exact add _ _ h h'
  | monomial _ _ h =>
    rw [pow_succ, ← mul_assoc, map_mul, eval_X]
    exact mul _ _ h z

theorem N_eval (f : (BCris p)[X]) : N p (eval p f) = -eval p (derivative f) := by
  induction f using Polynomial.induction_on with
  | C => rw [eval_C, N_cris, derivative_C, map_zero, neg_zero]
  | add _ _ h h' => rw [map_add, map_add, h, h', map_add, map_add, neg_add]
  | monomial _ _ h =>
    rw [pow_succ, ← mul_assoc, map_mul, eval_X, N_mul, derivative_mul, h, N_z,
      derivative_X, mul_one, map_add, map_mul _ _ X, eval_X, neg_add, neg_mul,
      mul_neg, mul_one]

theorem N_smul_cris (a : BCris p) (x : BSt p) : N p (a • x) = a • N p x := by
  rw [Algebra.smul_def, N_mul, N_cris, zero_mul, zero_add, Algebra.smul_def]

theorem N_eq_zero {x : BSt p} : N p x = 0 ↔ ∃ a : BCris p, algebraMap _ _ a = x := by
  refine ⟨fun h => ?_, by rintro ⟨a, rfl⟩; exact N_cris a⟩
  obtain ⟨f, rfl⟩ := (eval_bijective p).surjective x
  rw [N_eval, neg_eq_zero, ← map_zero (eval p)] at h
  exact ⟨f.coeff 0, by
    rw [← eval_C, ← eq_C_of_derivative_eq_zero ((eval_bijective p).injective h)]⟩

variable (p) in
theorem N_surjective : Function.Surjective (N p) := by
  intro x
  obtain ⟨f, rfl⟩ := (eval_bijective p).surjective x
  induction f using Polynomial.induction_on' with
  | add _ _ h h' =>
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy⟩ := h'
    exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩
  | monomial n a =>
    have : IsUnit ((n + 1 : ℕ) : BCris p) := by
      rw [← map_natCast (algebraMap ℚ_[p] (BCris p))]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.succ_ne_zero)).map _
    obtain ⟨b, hb⟩ := this.exists_left_inv
    exact ⟨-eval p (monomial (n + 1) (a * b)), by
      rw [map_neg, N_eval, neg_neg, derivative_monomial, mul_assoc, hb, mul_one, Nat.add_sub_cancel]⟩

theorem iterate_N_eval (f : (BCris p)[X]) (n : ℕ) :
    (N p)^[n] (eval p f) = ((-1 : ℚ_[p]) ^ n) • eval p (derivative^[n] f) := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, N_eval, pow_succ, mul_smul, neg_one_smul,
      Function.iterate_succ_apply']

theorem N_nil (x : BSt p) : ∃ n : ℕ, (N p)^[n] x = 0 := by
  obtain ⟨f, rfl⟩ := (eval_bijective p).surjective x
  exact ⟨f.natDegree + 1, by
    rw [iterate_N_eval, iterate_derivative_eq_zero (Nat.lt_succ_self _), map_zero, smul_zero]⟩

theorem N_phi (x : BSt p) : N p (phi p x) = p * phi p (N p x) := by
  induction x using induction_on with
  | cris a => rw [phi_cris, N_cris, N_cris, map_zero, mul_zero]
  | z =>
    rw [phi_z, ← nsmul_eq_mul, map_nsmul, N_z, map_neg, map_one, nsmul_eq_mul]
  | add _ _ h h' => rw [map_add, map_add, h, h', map_add, map_add, mul_add]
  | mul _ _ h h' =>
    rw [map_mul, N_mul, h, h', N_mul, map_add, map_mul, map_mul, mul_add, mul_assoc,
      mul_left_comm _ (p : BSt p)]

theorem smul_N (g : Gp p) (x : BSt p) : g • N p x = N p (g • x) := by
  induction x using induction_on with
  | cris a => rw [smul_cris, N_cris, N_cris, smul_zero]
  | z =>
    obtain ⟨c, hc⟩ := smul_z g
    rw [hc, map_add, map_smul, N_z, t, N_cris, smul_zero, add_zero, smul_neg, smul_one]
  | add _ _ h h' => rw [map_add, smul_add, h, h', smul_add, map_add]
  | mul _ _ h h' => rw [N_mul, smul_add, smul_mul', smul_mul', h, h', smul_mul', N_mul]

theorem smul_phi (g : Gp p) (x : BSt p) : g • phi p x = phi p (g • x) := by
  induction x using induction_on with
  | cris a => rw [phi_cris, smul_cris, smul_cris, phi_cris, BCris.smul_phi]
  | z =>
    obtain ⟨c, hc⟩ := smul_z g
    have hp : g • (p : BSt p) = p :=
      map_natCast (MulSemiringAction.toRingHom _ _ g) _
    rw [phi_z, smul_mul', hc, map_add, map_smul, phi_z, phi_t, mul_add, hp,
      mul_smul_comm]
  | add _ _ h h' => rw [map_add, smul_add, h, h', smul_add, map_add]
  | mul _ _ h h' => rw [map_mul, smul_mul', h, h', smul_mul', map_mul]

end OAI.NumberTheory.Langlands.BSt

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

namespace PeriodAux

variable {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

@[elab_as_elim] private theorem step (n : ℤ) {motive : ℤ → Prop} (zero : motive 0)
    (step : ∀ n, motive (1 + n) ↔ motive n) : motive n := by
  induction n using Int.induction_on with
  | zero => exact zero
  | succ n ih => rwa [add_comm, step]
  | pred n ih => rwa [← step, add_comm 1, sub_add_cancel]

/-- Integer iteration respects semiconjugation. -/
theorem intertwine_zpow (f : A → B) (u : A ≃ₐ[k] A) (v : B ≃ₐ[k] B)
    (h : ∀ x, f (u x) = v (f x)) (n : ℤ) (x : A) : f ((u ^ n) x) = (v ^ n) (f x) := by
  induction n using step with
  | zero => rw [zpow_zero, zpow_zero]; rfl
  | step n => rw [zpow_one_add, zpow_one_add, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      h, v.injective.eq_iff]

theorem eigen_zpow (u : A ≃ₐ[k] A) {x : A} {c : k} (hc : c ≠ 0)
    (h : u x = c • x) (n : ℤ) : (u ^ n) x = c ^ n • x := by
  induction n using step with
  | zero => rw [zpow_zero, zpow_zero, one_smul]; rfl
  | step n =>
    rw [add_comm 1, zpow_add_one, AlgEquiv.mul_apply, h, map_smul, add_comm _ 1,
      zpow_add₀ hc, zpow_one, mul_smul, smul_right_inj hc]

end PeriodAux

open PeriodAux

variable {p : ℕ} [Fact p.Prime]

private theorem pne : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero

private theorem psmul {A : Type} [CommRing A] [Algebra ℚ_[p] A] (x : A) :
    (p : ℚ_[p]) • x = p * x := by rw [Algebra.smul_def, map_natCast]

variable [PeriodRings] [PeriodRingFacts]

namespace BCris

theorem smul_phi_zpow (g : Gp p) (n : ℤ) (x : BCris p) :
    g • (phi p ^ n) x = (phi p ^ n) (g • x) :=
  intertwine_zpow (g • ·) _ _ (smul_phi g) n x

variable (p) in
theorem phi_zpow_t (n : ℤ) : (phi p ^ n) (t p) = (p : ℚ_[p]) ^ n • t p :=
  eigen_zpow _ pne (by rw [psmul, phi_t]) n

theorem phi_zpow_unram {g : Gp p} (hg : periodUnram.IsFrob g) (n : ℤ)
    (x : periodUnram p) : (phi p ^ n) (unram p x) = (g ^ n) • unram p x := by
  rw [smul_unram, map_zpow]
  exact (intertwine_zpow (unram p) (periodUnram.restrict g) (phi p)
    (fun y => by rw [phi_unram hg, smul_unram]) n x).symm

end BCris

namespace BSt

theorem smul_phi_zpow (g : Gp p) (n : ℤ) (x : BSt p) :
    g • (phi p ^ n) x = (phi p ^ n) (g • x) :=
  intertwine_zpow (g • ·) _ _ (smul_phi g) n x

variable (p) in
theorem phi_zpow_t (n : ℤ) : (phi p ^ n) (t p) = (p : ℚ_[p]) ^ n • t p :=
  eigen_zpow _ pne (by rw [psmul, phi_t]) n

theorem phi_zpow_unram {g : Gp p} (hg : periodUnram.IsFrob g) (n : ℤ)
    (x : periodUnram p) : (phi p ^ n) (unram p x) = (g ^ n) • unram p x := by
  rw [smul_unram, map_zpow]
  exact (intertwine_zpow (unram p) (periodUnram.restrict g) (phi p)
    (fun y => by rw [phi_unram hg, smul_unram]) n x).symm

variable (p) in
theorem phi_zpow_z (n : ℤ) : (phi p ^ n) (z p) = (p : ℚ_[p]) ^ n • z p :=
  eigen_zpow _ pne (by rw [psmul, phi_z]) n

theorem phi_zpow_cris (n : ℤ) (x : BCris p) :
    (phi p ^ n) (algebraMap _ _ x) = algebraMap _ _ ((BCris.phi p ^ n) x) :=
  (intertwine_zpow _ _ _ (fun x => (phi_cris x).symm) n x).symm

theorem N_phi_zpow (n : ℤ) (x : BSt p) :
    N p ((phi p ^ n) x) = (p : ℚ_[p]) ^ n • (phi p ^ n) (N p x) := by
  induction n using step with
  | zero => rw [zpow_zero, zpow_zero, one_smul]; rfl
  | step n =>
    rw [zpow_one_add, AlgEquiv.mul_apply, AlgEquiv.mul_apply, N_phi, ← psmul,
      zpow_add₀ pne, zpow_one, mul_smul, smul_right_inj pne, ← map_smul,
      (phi p).injective.eq_iff]

end BSt
end OAI.NumberTheory.Langlands
