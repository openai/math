module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Forms
import Mathlib.Tactic.LinearCombination

/-!
# Coordinate frames for binary forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open AddMonoidAlgebra

variable {R S : Type} [CommRing R] [CommRing S]

def rowB (a b : R) : R[PairN] := single (1, 0) a + single (0, 1) b

def pullB (p q : R × R) : R[PairN] →ₐ[R] R[PairN] :=
  evalB (rowB p.1 q.1) (rowB p.2 q.2)

/-- Change frame, p q columns. -/
def frameM (n : ℕ) (p q : R × R) : Matrix (Fin n) (Fin n) R :=
  subM (win n) (win n) (pullB p q)

variable (n : ℕ) (p q u v : R × R)

lemma rowB_lin (p : R × R) : lin p = rowB (-p.2) p.1 := by
  rw [lin_eq, rowB, add_comm, sub_eq_add_neg, single_neg]

lemma pullB_row (a b : R) :
    pullB p q (rowB a b) = rowB (a * p.1 + b * p.2) (a * q.1 + b * q.2) := by
  simp [pullB, rowB, evalB_single, smul_add, single_add]
  abel

lemma pullB_lin : pullB p q (lin u) = lin (detB q u, detB u p) := by
  simp only [rowB_lin, pullB_row, detB]
  congr 1 <;> ring

lemma frameM_apply (i j : Fin n) :
    frameM n p q i j =
      (rowB p.1 q.1 ^ (win n i).1 * rowB p.2 q.2 ^ (win n i).2).coeff (win n j) := by
  simp only [frameM, subM_apply, pullB, evalB_single, one_smul]

lemma frameM_map (σ : R →+* S) :
    frameM n (pairMap σ p) (pairMap σ q) = (frameM n p q).map σ := by
  ext
  simp only [frameM_apply, Matrix.map_apply]
  rw [← coeff_mapRingHom]
  simp only [map_mul, map_pow, rowB, map_add, mapRingHom_single]
  rfl

lemma Homog.rowB (a b : R) : Homog wt 1 (rowB a b) :=
  .add (.single rfl _) (.single rfl _)

def frameCol (p q u : R × R) : R × R :=
  (p.1 * u.1 + q.1 * u.2, p.2 * u.1 + q.2 * u.2)

lemma frameM_mul :
    frameM n p q * frameM n u v = frameM n (frameCol p q u) (frameCol p q v) := by
  ext i j
  rw [Matrix.mul_apply]
  rw [frameM_apply]
  have hw : On (· ∈ Set.range (win n)) (pullB p q (single (win n i) 1)) := by
    intro a ha
    rw [range_win,
      homog_evalB_single (Homog.rowB ..) (Homog.rowB ..) (win n i) 1 ha]
    exact range_win.mp (Set.mem_range_self _)
  refine (through_subM (win n) (win n) (pullB u v) _ hw j).trans ?_
  rw [show pullB p q = evalB _ _ from rfl, evalB_single, one_smul, map_mul, map_pow, map_pow, pullB_row, pullB_row]
  rfl

lemma frameM_dilate (a : R) :
    frameM n (1, 0) (0, a) = Matrix.diagonal (fun i => a ^ i.val) := by
  ext i j
  rw [frameM_apply, Matrix.diagonal_apply]
  simp [rowB, single_pow, Finsupp.single_apply]
  rfl

lemma frameM_id :
    frameM n (1, 0) (0, (1 : R)) = 1 := by
  rw [frameM_dilate]
  ext
  simp [Matrix.diagonal_apply, Matrix.one_apply]

lemma frameM_left_inv (h : detB q p = 1) :
    frameM n (q.2, -p.2) (-q.1, p.1) * frameM n p q = 1 := by
  rw [frameM_mul, ← frameM_id]
  unfold detB at h
  congr 1 <;> simp only [frameCol, Prod.mk.injEq] <;> constructor
  · linear_combination h
  · ring
  · ring
  · linear_combination h

lemma frameM_scale (a : R) :
    frameM n p (a • q) = frameM n p q * Matrix.diagonal (fun i => a ^ i.val) := by
  rw [← frameM_dilate, frameM_mul]
  congr 1
  · simp [frameCol]
  · ext <;> simp [frameCol, mul_comm]

variable {n} {m k : ℕ}

lemma frameM_lin (he : n - k = m) :
    short n m (lin u ^ k) * frameM n p q =
      frameM m p q * short n m (lin (detB q u, detB u p) ^ k) := by
  have h : pullB p q (lin u ^ k) = lin (detB q u, detB u p) ^ k := by
    rw [map_pow, pullB_lin]
  rw [← h]
  exact cov_subM ((Homog.linPow ..).fits he) _
    (h.symm ▸ (Homog.linPow ..).fits he)

/-- Initial columns of the frame matrix. -/
def jetsM (n k : ℕ) (p q : R × R) : Matrix (Fin n) (Fin k) R :=
  .of fun i j => if h : j.val < n then frameM n p q i ⟨j.val, h⟩ else 0

lemma jetsM_map (σ : R →+* S) :
    jetsM n k (pairMap σ p) (pairMap σ q) = (jetsM n k p q).map σ := by
  ext
  simp [jetsM, frameM_map, apply_dite σ]

lemma jetsM_apply (hk : k ≤ n) (i : Fin n) (j : Fin k) :
    jetsM n k p q i j = frameM n p q i (Fin.castLE hk j) :=
  dite_eq_left (j.isLt.trans_le hk)

lemma mul_jetsM (hk : k ≤ n) {I : Type} (A : Matrix I (Fin n) R) (i : I) (j : Fin k) :
    (A * jetsM n k p q) i j = (A * frameM n p q) i (Fin.castLE hk j) := by
  simp only [Matrix.mul_apply, jetsM_apply p q hk]

lemma jetsM_split (h : detB q p = 1) (hk : k ≤ n) :
    ∃ B : Matrix (Fin k) (Fin n) R, B * jetsM n k p q = 1 := by
  let A := frameM n (q.2, -p.2) (-q.1, p.1)
  refine ⟨.of fun i j => A (Fin.castLE hk i) j, ?_⟩
  ext i j
  change (A * jetsM n k p q) (Fin.castLE hk i) j = _
  rw [mul_jetsM p q hk]
  simp [A, frameM_left_inv _ p q h, Matrix.one_apply]

lemma jetsM_killed (h : detB q p = 1) (hk : k ≤ n) (he : n - k = m) :
    short n m (lin p ^ k) * jetsM n k p q = 0 := by
  have hl : lin (detB q p, detB p p) ^ k = single (0, k) 1 := by
    have he' : detB p p = 0 := by simp [detB, mul_comm]
    simp [lin_eq, h, he', single_pow]
  ext i j
  rw [mul_jetsM p q hk, frameM_lin p q p he, hl, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  rw [short_single (by simpa [wt_apply] using he), ite_eq_right, mul_zero]
  change ¬ l.val + k = j.val
  omega

lemma jetsM_scaled (a : R) (hk : k ≤ n) :
    ∃ B : Matrix (Fin n) (Fin k) R,
      frameM n p (a • q) * B = (a ^ k) • jetsM n k p q := by
  refine ⟨.of fun i j => if i = Fin.castLE hk j then a ^ (k - j.val) else 0, ?_⟩
  ext i j
  rw [Matrix.mul_apply, frameM_scale]
  simp [jetsM_apply p q hk]
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le j.isLt.le, mul_comm]

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
