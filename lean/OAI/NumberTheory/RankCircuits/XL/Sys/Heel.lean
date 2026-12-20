module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Stock

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Auto Filter
open scoped Topology

def heel (T : Finset Primes) : GA :=
  GA.of (fun q => if q ∈ T then GL2.diagA (uniformizer q) else 1)
    (T.finite_toSet.eventually_cofinite_notMem.mono fun q hq => by
      rw [ite_eq_right (show q ∉ T from hq)]
      exact Subgroup.one_mem _)

variable {T : Finset Primes} {q : Primes}

lemma heel_in (hq : q ∈ T) : evG q (heel T) = GL2.diagA (uniformizer q) := ite_eq_left hq

lemma heel_out (hq : q ∉ T) : evG q (heel T) = 1 := ite_eq_right hq

lemma heel_conj (T) (hq : q ∈ T) (k : Kq q) (hk : k ∈ ball q 1) :
    (evG q (heel T))⁻¹ * kin q k * evG q (heel T) ∈ (flag q 2).map (kin q) := by
  obtain ⟨-,hb,hc,-⟩ := (mem_ball_entries ..).mp hk
  rw [residue_eq_zero_iff, pow_one] at hb hc
  obtain ⟨b,eb⟩ := hb
  let y : Kq q := ⟨k.a, b, k.c * q.val, k.d, by
    rw [show b * (k.c * q.val) = k.b * k.c by rw [eb]; ring]
    exact k.unit⟩
  refine ⟨y,?_,?_⟩
  · rw [SetLike.mem_coe, mem_flag, residue_eq_zero_iff, sq]
    exact mul_dvd_mul hc dvd_rfl
  rw [heel_in hq, mul_assoc, eq_inv_mul_iff_mul_eq]
  apply GL2.ext <;> simp [y, eb]
  ring

variable {X : Type*} [MulAction GA X] {x : X}

lemma heel_shift (hq : q ∈ T) (c : Centered x) (hx : Stable q (flag q 2) x) :
    Stable q (pool q 1) (heel T • x) :=
  pool_of_ball (c.shift _) (hx.shift _ (heel_conj T hq))

lemma heel_same (hq : q ∉ T) {U : Subgroup (Kq q)} (hx : Stable q U x) :
    Stable q U (heel T • x) :=
  hx.shift_of_one (heel_out hq)

lemma gamma0_ne {p : Primes} (qp : q ≠ p) (N e : ℕ) (hN : 0 < N) :
    Level.gamma0 (N * p.val ^ e) q = flag q (N.factorization q.val) := by
  have ne : q.val ≠ p.val := fun h => qp (Subtype.ext h)
  rw [Level.gamma0_apply, Nat.factorization_mul hN.ne' (pow_ne_zero _ p.property.ne_zero)]
  simp [p.property.factorization_pow, ne]

lemma flag_to_pool (c : Centered x) {n} (hx : Stable q (flag q n) x) :
    Stable q (pool q n) x :=
  pool_of_ball c (hx.mono (ball_le_flag ..))
