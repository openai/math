module

import Mathlib.Data.Nat.Choose.Bounds

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot

/-!
# Bulk bounds degree and log-height
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Knot

open Polynomial Surf

def Low (h : ℕ) (p : WireZ) := ∀ i, (p.coeff i).natAbs ≤ h

structure Bulk (d : ℕ) (p : WireZ) : Prop where
  deg : p.natDegree ≤ d
  op : ∀ {h q}, Low h q → Low (2^d*h) (p*q)

namespace Bulk

variable {p q : WireZ} {d e : ℕ}

lemma height (hp : Bulk d p) : Low (2^d) p := by
  have : Low 1 1 := fun i => by simp [coeff_one]; split <;> simp
  simpa using hp.op this

lemma mono (hp : Bulk d p) (h : d ≤ e) : Bulk e p :=
  ⟨hp.deg.trans h, fun hq i => (hp.op hq i).trans (by gcongr)⟩

lemma zero : Bulk d 0 := ⟨by simp, fun _ i => by simp⟩

lemma add (hp : Bulk d p) (hq : Bulk d q) : Bulk (d+1) (p+q) := by
  refine ⟨(natDegree_add_le ..).trans (Nat.le_succ_of_le (max_le hp.deg hq.deg)), ?_⟩
  intro h r hr i
  rw [add_mul, coeff_add, pow_succ, mul_two, add_mul]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hp.op hr i) (hq.op hr i))

lemma neg (hp : Bulk d p) : Bulk d (-p) :=
  ⟨by simpa using hp.deg, fun hr i => by simpa using hp.op hr i⟩

lemma sub (hp : Bulk d p) (hq : Bulk d q) : Bulk (d+1) (p-q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg


lemma mul (hp : Bulk d p) (hq : Bulk e q) : Bulk (d+e) (p*q) :=
  ⟨natDegree_mul_le.trans (add_le_add hp.deg hq.deg), by
    intro h r hr; rw [pow_add, mul_assoc, mul_assoc]
    exact hp.op (hq.op hr)⟩

lemma cast {z : ℤ} (h : z.natAbs ≤ 2^d) : Bulk d (C z) :=
  ⟨by simp, fun hq i => by
    rw [coeff_C_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul h (hq i)⟩

lemma one : Bulk 0 1 := by simpa using cast (z := 1) (d := 0) (by simp)

lemma var : Bulk 1 X :=
  ⟨by simp, by
    intro h p hp i
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_X_mul]
      exact (hp i).trans (by omega)⟩

lemma pow (hp : Bulk d p) (n : ℕ) : Bulk (d*n) (p^n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

lemma theta (hp : Bulk d p) (i j : ℕ) : Bulk ((d+1)*i) (θ p i j) := by
  have hc : Bulk i (i.choose j : WireZ) := by
    simpa using cast (z := i.choose j) (d := i)
      (by simpa using Nat.choose_le_two_pow i j)
  exact ((hp.pow _).mul hc).mono (by rw [add_mul, one_mul]; gcongr; omega)


lemma sum {k} (f : Fin k → WireZ) (hp : ∀ i, Bulk d (f i)) :
    Bulk (d+k) (∑ i, f i) := by
  induction k with
  | zero => simpa using zero (d := d)
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    exact ((hp 0).mono (Nat.le_add_right d k)).add (ih _ fun _ => hp _)

lemma finite (p : WireZ) : ∃ d, Bulk d p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d,hp⟩ := hp
    obtain ⟨e,hq⟩ := hq
    exact ⟨_, (hp.mono (le_max_left d e)).add (hq.mono (le_max_right _ _))⟩
  | monomial n z =>
    rw [← C_mul_X_pow_eq_monomial]
    exact ⟨_, (cast Nat.lt_two_pow_self.le).mul (var.pow n)⟩

end Bulk

/-- Coefficientwise in outer variable. -/
def Pack (d : ℕ) (p : WireZ[X]) := ∀ i, Bulk d (p.coeff i)

namespace Pack

variable {p q : WireZ[X]} {d e : ℕ} {a : WireZ}

lemma mono (hp : Pack d p) (h : d ≤ e) : Pack e p := fun i => (hp i).mono h

lemma zero : Pack d 0 := fun i => by simpa using Bulk.zero (d := d)

lemma sub (hp : Pack d p) (hq : Pack d q) : Pack (d+1) (p-q) :=
  fun i => by simpa using (hp i).sub (hq i)


lemma one : Pack 0 1 := by
  intro i
  rw [coeff_one]
  split
  · exact Bulk.one
  exact Bulk.zero

lemma scale (hp : Pack d p) (ha : Bulk e a) : Pack (d+e) (C a * p) :=
  fun i => by rw [coeff_C_mul, add_comm]; exact ha.mul (hp i)

lemma shift (hp : Pack d p) (ha : Bulk e a) : Pack (d+(e+1)) ((X-C a) * p) := by
  rw [sub_mul, ← add_assoc]
  refine sub ?_ (hp.scale ha)
  rintro (_|i)
  · simp; exact Bulk.zero
  · rw [coeff_X_mul]
    exact (hp i).mono (by omega)

lemma jet (ha : Bulk e a) (i : ℕ) : Pack ((e+1)*i) ((X-C a)^i) := by
  induction i with
  | zero => rw [pow_zero, mul_zero]; exact one
  | succ i ih => rw [pow_succ', Nat.mul_succ]; exact ih.shift ha

end Pack
end Knot
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
