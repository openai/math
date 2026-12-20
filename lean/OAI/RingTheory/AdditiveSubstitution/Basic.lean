module

public import OAI.RingTheory.AdditivePolynomial

/-!
# Twisted additive substitutions

An additive substitution `(n, c)` acts on one-variable series by raising coefficients to
the power `q = p ^ n` and substituting the separable additive polynomial `c` for `X`.
This describes an additive cover of the line without adjoining `q`-th roots to the field.
After adjoining these roots, the polynomial obtained by extracting the roots of the
coefficients of `c` defines the cover.

We define composition and prove two lemmas about the image of a semilinear projection
on the polynomial ring.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory

open Polynomial

/-- A substitution, consisting of a Frobenius exponent `n` and a separable
additive polynomial `c`. -/
@[ext]
structure AdditiveSubstitution (p : ℕ) (K : Type*) [Field K] where
  twist : ℕ
  cover : Polynomial K
  isAdditive : IsAdditivePolynomial p cover
  linear_ne_zero : cover.coeff 1 ≠ 0

namespace AdditiveSubstitution

variable {p : ℕ} {K L : Type*} [Field K] [Field L]

/-- Trivial substitution. -/
def id (p : ℕ) (K : Type*) [Field K] : AdditiveSubstitution p K where
  twist := 0
  cover := X
  isAdditive := .X
  linear_ne_zero := by simp

@[simp] theorem twist_id : (id p K).twist = 0 := rfl
@[simp] theorem cover_id : (id p K).cover = X := rfl

variable (A B : AdditiveSubstitution p K)

theorem natDegree_cover_pos : 0 < A.cover.natDegree :=
  le_natDegree_of_ne_zero A.linear_ne_zero

/-- Transport of a substitution along a field embedding. -/
def map (φ : K →+* L) : AdditiveSubstitution p L where
  twist := A.twist
  cover := A.cover.map φ
  isAdditive := A.isAdditive.map φ
  linear_ne_zero := by rw [coeff_map]; exact (map_ne_zero φ).mpr A.linear_ne_zero

@[simp] theorem twist_map (φ : K →+* L) : (A.map φ).twist = A.twist := rfl
@[simp] theorem cover_map (φ : K →+* L) : (A.map φ).cover = A.cover.map φ := rfl

variable [Fact p.Prime]

theorem q_ne_zero : p ^ A.twist ≠ 0 :=
  _root_.pow_ne_zero _ (NeZero.ne p)

theorem q_pos : 0 < p ^ A.twist :=
  Nat.pos_of_ne_zero A.q_ne_zero

section
variable [CharP K p]

/-- Composition of substitutions. The action on series applies A first, then B. -/
def trans : AdditiveSubstitution p K where
  twist := A.twist + B.twist
  cover := (A.cover.map (iterateFrobenius K p B.twist)).comp B.cover
  isAdditive := (A.isAdditive.map _).comp B.isAdditive
  linear_ne_zero := by
    rw [(A.isAdditive.map _).coeff_one_comp, coeff_map]
    exact mul_ne_zero ((map_ne_zero _).mpr A.linear_ne_zero) B.linear_ne_zero

@[simp] theorem twist_trans : (A.trans B).twist = A.twist + B.twist := rfl

theorem cover_trans :
    (A.trans B).cover = (A.cover.map (iterateFrobenius K p B.twist)).comp B.cover := rfl

theorem natDegree_cover_trans :
    (A.trans B).cover.natDegree = A.cover.natDegree * B.cover.natDegree := by
  rw [cover_trans, natDegree_comp, natDegree_map_eq_of_injective (RingHom.injective _)]

@[simp] theorem trans_id : A.trans (id p K) = A := by
  apply AdditiveSubstitution.ext
  · simp
  · simp [cover_trans]

@[simp] theorem id_trans : (id p K).trans A = A := by
  apply AdditiveSubstitution.ext
  · simp
  · simp [cover_trans]

theorem trans_assoc (C : AdditiveSubstitution p K) : (A.trans B).trans C = A.trans (B.trans C) := by
  apply AdditiveSubstitution.ext
  · simp [add_assoc]
  · rw [cover_trans, cover_trans, cover_trans, cover_trans, map_comp, comp_assoc, twist_trans,
      add_comm B.twist, iterateFrobenius_add, Polynomial.map_map]

end

/-! Two algebraic helpers for the polynomial projection arguments. -/

variable {R : Type*} [CommRing R] [CharP R p]

theorem mem_of_eval₂_pow_mem (S : Subring R) (C : K →+* R)
    (hcoeff : ∀ i, C (A.cover.coeff i) ∈ S)
    (hinv : C ((A.cover.coeff 1)⁻¹) ∈ S)
    {x : R} (he : A.cover.eval₂ C x ∈ S)
    (n : ℕ) (hx : x ^ p ^ n ∈ S) : x ∈ S := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    apply ih
    suffices (C (A.cover.coeff 1) * x) ^ p ^ n ∈ S by
      have h := S.mul_mem (S.pow_mem hinv (p ^ n)) this
      rwa [← mul_pow, ← mul_assoc, ← map_mul, inv_mul_cancel₀ A.linear_ne_zero,
          map_one, one_mul] at h
    have h := S.pow_mem he (p ^ n)
    rw [eval₂_eq_sum, Polynomial.sum_def, sum_pow_char_pow,
      ← Finset.add_sum_erase _ _ (mem_support_iff.mpr A.linear_ne_zero), pow_one] at h
    have sub {a b : R} (hab : a + b ∈ S) (hb : b ∈ S) : a ∈ S := by
      simpa using S.sub_mem hab hb
    apply sub h
    apply S.sum_mem
    intro i hi
    rw [mul_pow]
    apply S.mul_mem (S.pow_mem (hcoeff i) _)
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨j, rfl⟩ := A.isAdditive _ (mem_support_iff.mp hi)
    cases j with
    | zero => exact (hne (pow_zero p)).elim
    | succ j =>
      rw [← pow_mul, ← pow_add, show j + 1 + n = n + 1 + j by omega, pow_add, pow_mul]
      exact S.pow_mem hx _

/-- If π is a semilinear projection along α then π maps B[X] into
T, provided X, Y and π(B) lie in T. -/
theorem exists_project_mem (C : K →+* R) (X Y : R) (α : R →+* R) (π : R →+ R)
    (αX : α X = A.cover.eval₂ C X) (αY : α Y = X ^ p ^ A.twist)
    (projection : ∀ x y, π (α x * y) = x * π y)
    (B : Subring K) (hB : ∀ i, A.cover.coeff i ∈ B) (hlinear : (A.cover.coeff 1)⁻¹ ∈ B)
    (T : Subring R) (hC : ∀ a ∈ B, π (C a) ∈ T) (hX : X ∈ T) (hY : Y ∈ T) :
    ∃ S : Subring R, X ∈ S ∧ (∀ a ∈ B, C a ∈ S) ∧ ∀ z ∈ S, π z ∈ T := by
  let P (z : R) := ∀ a ∈ B, π (C a * z) ∈ T
  let S : Subring R := {
    carrier := {x | ∀ z, P z → P (x * z)}
    zero_mem' := by intro _ _ _ _; simp
    one_mem' := by intro z _; rwa [one_mul]
    add_mem' := by
      intro x y hx hy z hz a ha
      rw [add_mul, mul_add, map_add]
      exact T.add_mem (hx z hz a ha) (hy z hz a ha)
    neg_mem' := by
      intro x hx z hz a ha
      rw [neg_mul, mul_neg, map_neg]
      exact T.neg_mem (hx z hz a ha)
    mul_mem' := by
      intro x y hx hy z hz
      rw [mul_assoc]
      exact hx _ (hy z hz)
  }
  have con (a) (ha : a ∈ B) : C a ∈ S := by
    intro z hz b hb
    rw [← mul_assoc, ← map_mul]
    exact hz _ (B.mul_mem hb ha)
  have act (x) (hx : x ∈ T) : α x ∈ S := by
    intro z hz a ha
    rw [mul_left_comm, projection]
    exact T.mul_mem hx (hz a ha)
  refine ⟨S, A.mem_of_eval₂_pow_mem S C (fun i => con _ (hB i)) (con _ hlinear)
    (αX ▸ act X hX) A.twist (αY ▸ act Y hY), con, fun z hz => ?_⟩
  have h1 : P 1 := by intro a ha; rw [mul_one]; exact hC a ha
  simpa using hz 1 h1 1 B.one_mem

end AdditiveSubstitution

end OAI.RingTheory
