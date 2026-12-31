module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski.Square
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski.Leading
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski.Echelon
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort

/-!
# Few singular parameters over a field (two:p:rank)

For echelon columns, the Wronskian determinant's leading term
is given by a matrix of binomial coefficients at the pivot degrees.
To calculate it we multiply each row j through by X^j.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski

open Matrix

open Polynomial

variable {K : Type} [Field K] {b r : ℕ}

private def W (Q : Matrix (Fin r) (Fin b) K) : Matrix (Fin b) (Fin b) K[X] :=
  wr b r X * Q.map C

private def scaled (Q : Matrix (Fin r) (Fin b) K) : Matrix (Fin b) (Fin b) K[X] :=
  diagonal (fun j : Fin b => X ^ j.val) * W Q

private theorem scaled_coeff (Q : Matrix (Fin r) (Fin b) K) (j k : Fin b) (n : ℕ) :
    (scaled Q j k).coeff n =
      ∑ i : Fin r, if n = i.val then (i.val.choose j.val : K) * Q i k else 0 := by
  rw [scaled, diagonal_mul, W, mul_apply, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← coeff_C_mul_X_pow, map_apply, wr, of_apply]
  congr 1
  rcases lt_or_ge i.val j.val with lt | le
  · simp [Nat.choose_eq_zero_of_lt lt]
  · have eq : (X : K[X]) ^ i.val = X ^ j.val * X ^ (i.val - j.val) := by
      rw [← pow_add, Nat.add_sub_of_le le]
    rw [eq, C_mul, C_eq_natCast]
    rw [mul_right_comm _ _ (C _), mul_left_comm]

private theorem eval_W (Q : Matrix (Fin r) (Fin b) K) (u : K) :
    (W Q).det.eval u = (wr b r u * Q).det := by
  have ev : (Q.map C).map (evalRingHom u) = Q := by ext; simp
  change evalRingHom u (W Q).det = _
  rw [(evalRingHom u).map_det]
  change ((W Q).map (evalRingHom u)).det = _
  rw [W, Matrix.map_mul, map_wr, ev]
  simp

private theorem wr_degree [CharZero K]
    (Q : Matrix (Fin r) (Fin b) K) (e : Fin b → Fin r)
    (he : Function.Injective e)
    (lead : ∀ k, Q (e k) k = 1)
    (zero : ∀ k i, e k < i → Q i k = 0) :
    (W Q).det ≠ 0 ∧ (W Q).det.natDegree ≤ b * (r - b) := by
  let d := fun k => (e k).val
  have deg (j k) : (scaled Q j k).natDegree ≤ d k := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n lt
    rw [scaled_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    split
    · subst n; rw [zero _ _ lt, mul_zero]
    · rfl
  have coeffs : (of fun j k => (scaled Q j k).coeff (d k)) =
      of fun j k : Fin b => ((d k).choose j.val : K) := by
    ext j k
    rw [of_apply, of_apply, scaled_coeff]
    simp [d, Fin.val_injective.eq_iff, lead]
  obtain ⟨bd, coeff⟩ := leading _ d deg
  rw [coeffs] at coeff
  have nz : (scaled Q).det ≠ 0 := by
    intro eq
    rw [eq, coeff_zero] at coeff
    exact det_choose d (Fin.val_injective.comp he) coeff.symm
  -- Divide out the scale.
  rw [scaled, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum] at bd nz
  refine ⟨right_ne_zero_of_mul nz, ?_⟩
  rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz), natDegree_X_pow] at bd
  exact Nat.le_of_add_le_add_left (bd.trans (sum_bound e he))

/-- From a sample of n distinct parameters one can select n − b(r−b)
with nonsingular Wronskian. -/
theorem select [CharZero K] (P : Matrix (Fin r) (Fin b) K)
    (L : Matrix (Fin b) (Fin r) K) (h : (L * P).det ≠ 0)
    {n : ℕ} (u : Fin n → K) (hu : Function.Injective u) :
    ∃ f : Fin (n - b * (r - b)) → Fin n, Function.Injective f ∧
      ∀ i, (wr b r (u (f i)) * P).det ≠ 0 := by
  classical
  let bad := fun i => (wr b r (u i) * P).det = 0
  have bound : (Finset.univ.filter bad).card ≤ b * (r - b) := by
    obtain ⟨H, e, he, lead, zero⟩ := echelon P L h
    obtain ⟨nz, le⟩ := wr_degree (P * H) e he lead zero
    refine le_trans ?_ ((card_roots' _).trans le)
    refine le_trans ?_ (Multiset.toFinset_card_le _)
    refine Finset.card_le_card_of_injOn u (fun i hi => ?_) hu.injOn
    have eq : (wr b r (u i) * P).det = 0 := (Finset.mem_filter.mp hi).2
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by
      rw [IsRoot, eval_W, ← Matrix.mul_assoc, det_mul, eq, zero_mul]))
  let s := Finset.univ.filter (fun i => ¬bad i)
  have hs : n - b * (r - b) ≤ s.card := by
    have eq := Finset.card_filter_add_card_filter_not (s := Finset.univ) bad
    rw [Finset.card_univ, Fintype.card_fin] at eq
    dsimp [s]
    omega
  exact ⟨s.orderEmbOfCardLe hs, (s.orderEmbOfCardLe hs).injective,
    fun i => (Finset.mem_filter.mp (s.orderEmbOfCardLe_mem hs i)).2⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski
