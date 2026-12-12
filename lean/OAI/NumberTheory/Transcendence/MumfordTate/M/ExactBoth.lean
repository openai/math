module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactMoves

/-!
# Matrices for direct sums of sequences
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)

variable {I : Type} {F T : I → Type}

variable {S L' : Type} [CommRing S] [CommRing L']

lemma blockIn_map (i : I) (f : S →+* L') :
    (blockIn F S i).map f = blockIn F L' i := MatrixApprox.basisMap_map ..

lemma blockOut_map (i : I) (f : S →+* L') :
    (blockOut F S i).map f = blockOut F L' i :=
  congrArg transpose (blockIn_map i f)

lemma in_map (i : I) (f : S →+* L') :
    (inBoth F T S i).map f = inBoth F T L' i := by
  simp only [inBoth,fromBlocks_map,blockIn_map,cast_zero]

lemma out_map (i : I) (f : S →+* L') :
    (outBoth F T S i).map f = outBoth F T L' i := by
  simp only [outBoth,fromBlocks_map,blockOut_map,cast_zero]

variable [Fintype I] [∀ i, Fintype (F i)] [∀ i, Fintype (T i)]

lemma out_in_ne {i j : I} (h : i ≠ j) :
    outBoth F T S i * inBoth F T S j = 0 := by
  simp [outBoth,inBoth, fromBlocks_multiply, blockOut_blockIn_ne _ _ h]

variable [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (T i)]

lemma out_in (i : I) :
    outBoth F T S i * inBoth F T S i = 1 := by
  simp [outBoth,inBoth, fromBlocks_multiply, blockOut_blockIn, fromBlocks_one]

variable (A D : ∀ i, Matrix (F i ⊕ T i) (F i ⊕ T i) S)

lemma out_both (i : I) :
    outBoth F T S i * bothMatrix A = A i * outBoth F T S i := by
  rw [bothMatrix, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc]
  rw [Finset.sum_eq_single i, out_in, Matrix.one_mul]
  · intro j _ h; rw [out_in_ne h.symm, Matrix.zero_mul, Matrix.zero_mul]
  · simp

lemma both_in (i : I) :
    bothMatrix A * inBoth F T S i = inBoth F T S i * A i := by
  rw [bothMatrix, Matrix.sum_mul]
  simp only [Matrix.mul_assoc]
  rw [Finset.sum_eq_single i, out_in, Matrix.mul_one]
  · intro j _ h; rw [out_in_ne h, Matrix.mul_zero, Matrix.mul_zero]
  · simp

lemma out_ext {p : Type} {X Y : Matrix (Sigma F ⊕ Sigma T) p S}
    (h : ∀ i, outBoth F T S i * X = outBoth F T S i * Y) : X = Y := by
  classical
  refine mat_rows_ext (blockOut_ext fun i => ?_) (blockOut_ext fun i => ?_)
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← msq_matFst _ (blockOut T S i),
      Matrix.mul_assoc, Matrix.mul_assoc]
    exact congrArg _ (h i)
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← msq_matSnd (blockOut F S i),
      Matrix.mul_assoc, Matrix.mul_assoc]
    exact congrArg _ (h i)

lemma both_mul :
    bothMatrix A * bothMatrix D = bothMatrix (fun i => A i * D i) :=
  out_ext fun i => by
    rw [← Matrix.mul_assoc, out_both, Matrix.mul_assoc, out_both, out_both,
      Matrix.mul_assoc]

lemma both_map (f : S →+* L') :
    (bothMatrix A).map f = bothMatrix (fun i => (A i).map f) :=
  out_ext fun i => by
    rw [out_both, ← out_map i f, ← Matrix.map_mul, out_both, Matrix.map_mul]

lemma both_smul (x : S) :
    x • bothMatrix A = bothMatrix (fun i => x • A i) :=
  out_ext fun _ => by rw [Matrix.mul_smul, out_both, out_both, Matrix.smul_mul]

lemma both_neg :
    -bothMatrix A = bothMatrix (fun i => -A i) := by
  simpa using both_smul A (-1)

variable [DecidableEq I]

lemma both_one :
    bothMatrix (fun i => (1 : Matrix (F i ⊕ T i) _ S)) = 1 :=
  out_ext fun i => by rw [out_both, Matrix.one_mul, Matrix.mul_one]

lemma sum_in_out :
    ∑ i, inBoth F T S i * outBoth F T S i = 1 := by
  simpa only [bothMatrix, Matrix.mul_one] using both_one (F:=F) (T:=T) (S:=S)

lemma both_pow (n : ℕ) :
    (bothMatrix A)^n = bothMatrix (fun i => A i ^ n) := by
  induction n with
  | zero => simp only [pow_zero, both_one]
  | succ n ih => simp only [pow_succ, ih, both_mul]

lemma both_nil (h : ∀ i, IsNilpotent (A i)) :
    IsNilpotent (bothMatrix A) := by
  choose n hn using h
  refine ⟨Finset.univ.sup n, out_ext fun i => ?_⟩
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ i))
  rw [both_pow, out_both, e, pow_add, hn, zero_mul, Matrix.zero_mul, Matrix.mul_zero]

def glBoth (X : ∀ i, GL (F i ⊕ T i) S) : GL (Sigma F ⊕ Sigma T) S where
  val := bothMatrix (fun i => (X i).val)
  inv := bothMatrix (fun i => (X i)⁻¹.val)
  val_inv := by simp [both_mul, both_one]
  inv_val := by simp [both_mul, both_one]

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
