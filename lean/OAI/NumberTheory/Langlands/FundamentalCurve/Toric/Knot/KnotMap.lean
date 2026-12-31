module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Picker matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Knot

open Polynomial Finset Surf
open scoped Kronecker

variable {n N F T L k : ℕ}
  {R S : Type} [CommRing R] [CommRing S]

def slot (n F i : ℕ) := n*F + n.factorial*i

def pass (n N F T : ℕ) : Matrix (Fin T) (Fin N) R :=
  .of fun i b => if b.val = slot n F i then 1 else 0

def strand (g : Kit n) (k : ℕ) (a : Fin n) (s i j : ℕ) :=
  part (g.p k) a i j * X^(n.factorial*s)

def send (g : Kit n) (N F L k : ℕ) (a : Fin n) :
    Matrix (Fin L × Fin F) (Fin N × Fin F) R :=
  .of fun row col =>
    ((strand g k a row.1 row.2 col.2).coeff col.1 : R)

lemma map_pass (σ : R →+* S) :
    (pass n N F T).map σ = pass n N F T := by
  ext; simp [pass,apply_ite σ]

lemma map_send (g : Kit n) (a) (σ : R →+* S) :
    (send g N F L k a).map σ = send g N F L k a := by
  ext; simp [send]

structure Fit (g : Kit n) (N F T L k : ℕ) : Prop where
  size : F = n*k
  room : g.d*F + n.factorial*T ≤ N
  chop : T-F = L


lemma slot_inj (n F) : Function.Injective (slot n F) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left n.factorial_pos (Nat.add_left_cancel h)

namespace Fit

variable {g : Kit n} (h : Fit g N F T L k)

include h

lemma slot_lt (i : Fin T) : slot n F i < N :=
  lt_of_lt_of_le
    (add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ g.ge)
      (Nat.mul_lt_mul_of_pos_left i.isLt n.factorial_pos)) h.room

lemma strand_deg (a) (s : Fin L) (i : Fin F) (j) :
    (strand g k a s i j).natDegree < N := by
  have ht := ((g.ok k).tame (show i.val < _ from i.isLt.trans_eq h.size) a j).1
  rw [← h.size] at ht
  have hs := Nat.mul_lt_mul_of_pos_left
    (s.isLt.trans_le (h.chop ▸ Nat.sub_le T F)) n.factorial_pos
  exact natDegree_mul_le.trans_lt ((add_lt_add_of_le_of_lt ht
    ((natDegree_X_pow_le _).trans_lt hs)).trans_le h.room)

lemma strand_bound (a) (s) (i : Fin F) (j b) :
    ((strand g k a s i j).coeff b).natAbs ≤ 2^(g.d*F) := by
  have ht := ((g.ok k).tame (show i.val < _ from i.isLt.trans_eq h.size) a j).2
  rw [← h.size] at ht
  rw [strand, coeff_mul_X_pow']
  split
  · exact ht _
  · simp


lemma strand_sum (s) (i : Fin F) (j) :
    ∑ a, strand g k a s i j =
      if i.val = j then lag n ^ F * X^(n.factorial*s) else 0 := by
  unfold strand
  rw [← sum_mul, (g.ok k).glue (show i.val < _ from i.isLt.trans_eq h.size), ← h.size]
  split <;> simp

end Fit

def up (R : Type) [CommRing R] : WireZ →+* R[X] :=
  mapRingHom (Int.castRingHom R)

lemma up_coeff (p : WireZ) (b : ℕ) : (up R p).coeff b = (p.coeff b : R) :=
  coeff_map (Int.castRingHom R) _

lemma up_X : up R X = X := map_X _

lemma pass_word (h : T-F = L) (n) (s : Fin L) :
    (∑ t, fan T L F (1:R) s t • (X : R[X])^(slot n F t.val)) =
      up R (lag n ^ F * X^(n.factorial*s.val)) := by
  simp_rw [slot, pow_add, pow_mul, ← mul_smul_comm, ← mul_sum]
  rw [skim h]
  simp only [lag, map_mul, map_sub, map_pow, map_one, up_X, mul_pow]
  ring


lemma pass_chop (h : T-F = L) (n) (s : Fin L) (b : Fin N) :
    (fan T L F (1:R) * pass (R := R) n N F T) s b =
      ((lag n ^ F * X^(n.factorial*s.val)).coeff b : R) := by
  rw [← up_coeff, ← pass_word h]
  simp [Matrix.mul_apply, pass, finsetSum_coeff, coeff_X_pow]

lemma Fit.send_sum {g : Kit n} (h : Fit g N F T L k) :
    (∑ a, send g N F L k a) =
      (fan T L F (1:R) * pass (R := R) n N F T) ⊗ₖ (1 : Matrix (Fin F) (Fin F) R) := by
  ext ⟨s,i⟩ ⟨b,j⟩
  simp only [Matrix.sum_apply, send, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [pass_chop h.chop, Matrix.one_apply, ← Int.cast_sum, ← finsetSum_coeff,
    h.strand_sum]
  by_cases e : i=j <;> simp [Fin.val_inj, e]


lemma pass_rot (z : R) (hz : z^F = 1) :
    pass (R := R) n N F T * Matrix.diagonal (fun b : Fin N => z^b.val) =
      Matrix.diagonal (fun i : Fin T => (z^n.factorial)^i.val) * pass (R := R) n N F T := by
  ext i b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, pass, Matrix.of_apply]
  split
  · rename_i e
    rw [e, slot, pow_add, mul_comm n F, pow_mul, hz, one_pow, pow_mul]
    simp
  · rw [zero_mul,mul_zero]

end Knot
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
