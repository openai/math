module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.PoleCost
public import OAI.NumberTheory.Transcendence.Shared.JetMat
public import OAI.Analysis.PermutationMatrix

/-!
# Local cost of a block matrix

Including matrices of jets. For *Arithmetic estimates* H.12,11.2 and *p-adic Schanuel*.
Comparanda include Schanuel.Meromorphic (including for the block tactic);
the implementation here is particularly inspired by
`PadicSchanuel.HeightBounds.FourierFrameBounds` (cells, Pascal, cost calculus).
-/

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open Arith Real
open scoped Kronecker PowerSeries

public noncomputable section

variable {J K X Y Z W : Type} [Fintype J] [Field K]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] {ι : Type*}
  {e : J → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
  {h : J → ℝ} {m : J → ℤ} {b : ℝ}

lemma Quote.reindex {A : Matrix X Y (Puiseux J K)} (H : Quote e v σ h m b A)
    (f : X ≃ Z) (g : Y ≃ W) :
    Quote e v σ h m b (A.reindex f g) :=
  H.submatrix f.symm.injective g.symm.injective

lemma quote_pmat [DecidableEq Y] (f : Y ≃ X) : Quote e v σ h 0 0 (f.pmat (Puiseux J K)) := by
  rw [← Matrix.mul_one (f.pmat (Puiseux J K)), Equiv.pmat_mul]
  exact quote_one.submatrix f.symm.injective Function.injective_id

lemma quote_single [DecidableEq X] [DecidableEq Y] (i : X) (j : Y) :
    Quote e v σ h 0 0 (Matrix.single i j 1) := by
  have ok : opNorm v ((Matrix.single i j (1 : K)).map σ) ≤ exp 0 := by
    rw [Matrix.map_single, map_one, exp_zero]
    by_cases hv : v = none
    · subst v
      rw [opNorm_none, Matrix.l2_opNorm_single, norm_one]
    · refine opNorm_some_le v _ hv zero_le_one fun x y => ?_
      rw [Matrix.single_apply]
      split <;> simp
  simpa only [Matrix.map_single, map_one] using (quote_C (e := e) (h := h) ok)

lemma Bill.single [DecidableEq X] [DecidableEq Y] {f} (H : Bill e v σ h m b f)
    (i : X) (j : Y) :
    Quote e v σ h m b (Matrix.single i j f) := by
  simpa only [add_zero, Matrix.smul_single, smul_eq_mul, mul_one] using H.smul (quote_single i j)

lemma Quote.add_same {A B : Matrix X Y (Puiseux J K)}
    (H : Quote e v σ h m b A) (G : Quote e v σ h m b B) :
    Quote e v σ h m (b + infinity v) (A + B) := by
  refine H.add G (fun hv => ?_) (fun hv => by simp [infinity, hv])
  rw [← mul_two, exp_add, hv, infinity_none]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1]) (exp_pos b).le

lemma Bill.add_same {f g} (H : Bill e v σ h m b f) (G : Bill e v σ h m b g) :
    Bill e v σ h m (b + infinity v) (f + g) := H.quote.add_same G.quote

lemma quote_sum_same {A : ι → Matrix X Y (Puiseux J K)} {s : Finset ι}
    (H : ∀ i ∈ s, Quote e v σ h m b (A i)) :
    Quote e v σ h m (b + infinity v * s.card) (∑ i ∈ s, A i) := by
  apply quote_sum H
  · intro hv
    rw [hv, infinity_none, one_mul, add_comm, exp_add, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp s.card]) (exp_pos b).le
  · intro hv _ _
    simp [infinity, hv]

lemma quote_total [Fintype ι] {A : ι → Matrix X Y (Puiseux J K)}
    (H : ∀ i, Quote e v σ h m b (A i)) :
    Quote e v σ h m (b + infinity v * Fintype.card ι) (∑ i, A i) := by
  simpa only [Finset.card_univ] using quote_sum_same (s := Finset.univ) fun i _ => H i

lemma quote_total₂ {A : Z → W → Matrix X Y (Puiseux J K)}
    (H : ∀ i j, Quote e v σ h m b (A i j)) :
    Quote e v σ h m (b + infinity v * ((Fintype.card Z : ℝ) + Fintype.card W))
      (∑ i, ∑ j, A i j) := by
  rw [add_comm (Fintype.card Z : ℝ), mul_add, ← add_assoc]
  exact quote_total fun i => quote_total (H i)

lemma quote_entries {A : Matrix X Y (Puiseux J K)}
    (H : ∀ i j, Bill e v σ h m b (A i j)) :
    Quote e v σ h m (b + infinity v * ((Fintype.card X : ℝ) + Fintype.card Y)) A := by
  classical
  rw [Matrix.matrix_eq_sum_single A]
  exact quote_total₂ fun i j => (H i j).single i j

/-- Partition matrix into blocks, indexing blocks by first factor. -/
lemma quote_block {A : Matrix (Z × X) (W × Y) (Puiseux J K)}
    (H : ∀ i j, Quote e v σ h m b (A.submatrix (Prod.mk i) (Prod.mk j))) :
    Quote e v σ h m (b + infinity v * ((Fintype.card Z : ℝ) + Fintype.card W)) A := by
  classical
  have t : (∑ i, ∑ j, (Matrix.single i j 1) ⊗ₖ A.submatrix (Prod.mk i) (Prod.mk j)) = A := by
    ext ⟨i, x⟩ ⟨j, y⟩ : 1
    simp [Matrix.sum_apply, Matrix.single_apply, ite_mul, ite_and, Finset.sum_ite_irrel]
  rw [← t]
  refine quote_total₂ fun i j => ?_
  simpa only [zero_add] using (quote_single i j).kron (H i j)

/-- Partition into blocks by *last* factor. -/
lemma quote_block' {A : Matrix (X × Z) (Y × W) (Puiseux J K)}
    (H : ∀ i j, Quote e v σ h m b (A.submatrix (fun x => (x, i)) (fun y => (y, j)))) :
    Quote e v σ h m (b + infinity v * ((Fintype.card Z : ℝ) + Fintype.card W)) A :=
  (quote_block (A := A.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)) H).reindex
    (Equiv.prodComm _ _) (Equiv.prodComm _ _)

lemma quote_jetMat {d : ℕ} {M : Matrix X Y (PowerSeries (Puiseux J K))}
    (H : ∀ k < d, Quote e v σ h m b (M.map (PowerSeries.coeff k))) :
    Quote e v σ h m (b + infinity v * (2 * d)) (jetMat d M) := by
  rw [two_mul, show (d : ℝ) = Fintype.card (Fin d) by simp]
  apply quote_block'
  intro i j
  have t : (jetMat d M).submatrix (fun x => (x, i)) (fun y => (y, j)) =
      if j.val ≤ i.val then M.map (PowerSeries.coeff (i.val - j.val)) else 0 := by
    ext : 1
    split <;> rename_i hj <;> simp [jetMat_apply, hj]
  rw [t]
  split
  · exact H _ (lt_of_le_of_lt (Nat.sub_le ..) i.isLt)
  exact quote_zero

/-- The binomial tape (adapted from `Bourse.Yard.strip_choose`). -/
lemma bill_choose (d k : ℕ) : Bill e v σ h 0 (infinity v * d) (d.choose k) := by
  induction d generalizing k with
  | zero =>
    cases k
    · simpa using (bill_one (e := e) (σ := σ) (h := h))
    · simp only [Nat.choose_zero_succ, Nat.cast_zero]
      exact bill_zero
  | succ d ih =>
    cases k with
    | zero =>
      rw [Nat.choose_zero_right, Nat.cast_one]
      exact bill_one.mono_b (mul_nonneg (infinity_nonneg v) (Nat.cast_nonneg _))
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.cast_succ, mul_add, mul_one, Nat.cast_add]
      exact (ih k).add_same (ih (k + 1))

lemma quote_translateMat (r : ℕ) {d : ℕ} {x : Puiseux J K}
    (H : ∀ k < d, Bill e v σ h m b (x ^ k)) :
    Quote e v σ h m (b + infinity v * ((r : ℝ) + d * 2)) (translateMat r d x) := by
  have fee : b + infinity v * ((r : ℝ) + d * 2) =
      infinity v * d + b + infinity v * ((Fintype.card (Fin r) : ℝ) + Fintype.card (Fin d)) := by
    simp only [Fintype.card_fin]
    ring
  rw [fee]
  refine quote_entries fun i j => ?_
  rw [translateMat_apply]
  have h1 := (bill_choose j.val i.val).mul
    (H (j.val - i.val) (lt_of_le_of_lt (Nat.sub_le ..) j.isLt))
  rw [zero_add] at h1
  exact h1.mono_b (add_le_add_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr j.isLt.le) (infinity_nonneg v)) b)

end

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
