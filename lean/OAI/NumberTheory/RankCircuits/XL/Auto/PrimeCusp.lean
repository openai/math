module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Dial
public import OAI.NumberTheory.RankCircuits.XL.Auto.Deepen
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# The negative prime maneuver

An arithmetic lemma for invariance of loops in the Ihara proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

namespace PrimeCusp

variable (q : Primes) {N T : ℕ}

lemma prime (m a : ℤ) (hm : m ≠ 0) (h : IsCoprime a m) :
    ∃ l : ℕ, q.val < l ∧ Nat.Prime l ∧ ∃ t : ℤ, a + m*t = -l := by
  obtain ⟨l,g,p,e⟩ := Nat.forall_exists_prime_gt_and_zmodEq q.val
    (q := m.natAbs) (by simpa) (h.neg_left.of_isCoprime_of_dvd_right (Int.natAbs_dvd.mpr dvd_rfl))
  obtain ⟨t,r⟩ := Int.natAbs_dvd.mp (Int.modEq_iff_dvd.mp e)
  exact ⟨l,g,p,t, by omega⟩

lemma exponent {l : ℕ} (g : q.val < l) (p : l.Prime) (h : 2*T ∣ l+1) :
    ∃ r : ℕ, T ∣ r+1 ∧ ∃ b : ℤ, ((q.val : ℤ)^r)^2 - 1 = (l : ℤ)*b := by
  let r := (l-1) / 2
  obtain ⟨s,e⟩ := h
  rw [mul_assoc] at e
  have e' : r*2 = l-1 := by unfold r; omega
  refine ⟨r,⟨s,by omega⟩,?_⟩
  have : Fact l.Prime := ⟨p⟩
  have z : (q.val : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt q.property.pos g
  rw [← dvd_def, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← pow_mul,e',Int.cast_sub,Int.cast_pow,Int.cast_natCast,
    ZMod.pow_card_sub_one_eq_one z,Int.cast_one,sub_self]

lemma spin (u : ℚˣ) (a c x : ℚ) (hc : c ≠ 0)
    (e : x*a = ((u : ℚ)^2 - 1)*c) :
    (QG.dial u)⁻¹ • ratio a c = QG.lower x • ratio a c := by
  rw [QG.smul_ratio _ _ _ (.inr hc), QG.smul_ratio _ _ _ (.inr hc), ← map_inv]
  simp only [QG.dial_m, GL2.dial_a, GL2.dial_b, GL2.dial_c, GL2.dial_d, inv_inv,
    QG.lower_m, GL2.lower_a, GL2.lower_b, GL2.lower_c, GL2.lower_d,
    zero_mul,add_zero,zero_add,one_mul]
  rw [← ratio_mul _ _ u.ne_zero]
  congr 1
  · rw [mul_right_comm,Units.inv_mul,one_mul]
  · rw [e]; ring

lemma maneuver_coords (hN : N ≠ 0) (hT : 2*T ∣ N) {a c : ℤ} (cop : IsCoprime a c)
    (ha : (N : ℤ) ∣ a-1) (hc : (N : ℤ) ∣ c) (nz : c ≠ 0) :
    ∃ r : ℕ, T ∣ r+1 ∧
      ∃ U ∈ GammaQ N, U • (∞ : P) = ∞ ∧
      ∃ L ∈ GammaQ N, L • ((0 : ℚ) : P) = ↑(0 : ℚ) ∧
      (dialQ q ^ r)⁻¹ • U • ratio (a : ℚ) c = L • U • ratio (a : ℚ) c := by
  obtain ⟨l,g,p,t,e⟩ := prime q (N*c) a
    (mul_ne_zero (by exact_mod_cast hN) nz)
    ((cop.of_isCoprime_of_dvd_right hc).mul_right cop)
  have d : N ∣ l+1 := by
    have h : (N : ℤ) ∣ l+1 := by
      rw [show (l : ℤ)+1 = -(a-1) - N*c*t by omega,mul_assoc]
      exact dvd_sub (dvd_neg.mpr ha) (dvd_mul_right ..)
    exact_mod_cast h
  obtain ⟨r,dr,b,eb⟩ := exponent q g p (hT.trans d)
  have : NeZero N := ⟨hN⟩
  refine ⟨r,dr,_,GammaQ_upper N t,by simp, sgQ (SG.lower (c * -b)),?_,by simp [QG.smul_zero],?_⟩
  · have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hc
    rw [sgQ_mem_GammaQ]
    simp [z]
  have n : (c : ℚ) ≠ 0 := by exact_mod_cast nz
  have a' : QG.upper (N*(t : ℚ)) • ratio (a : ℚ) c = ratio (-(l : ℚ)) c := by
    rw [QG.smul_ratio _ _ _ (.inr n)]
    simp
    congr 1
    rw [mul_right_comm]
    exact_mod_cast e
  rw [a',SG.sgQ_lower,dialQ,← map_pow]
  apply spin _ _ _ _ n
  have k : ((q.val : ℚ)^r)^2 - 1 = (l : ℚ)*b := by exact_mod_cast eb
  rw [Int.cast_mul,Int.cast_neg,Units.val_pow_eq_pow_val,val_primeRat,k]
  ring

lemma maneuver (hN : N ≠ 0) (hT : 2*T ∣ N) {x : QG}
    (m : x ∈ GammaQ N) (h : x • (∞ : P) ≠ ∞) :
    ∃ r : ℕ, T ∣ r+1 ∧
      ∃ U ∈ GammaQ N, U • (∞ : P) = ∞ ∧
      ∃ L ∈ GammaQ N, L • ((0 : ℚ) : P) = ↑(0 : ℚ) ∧
      (dialQ q ^ r)⁻¹ • U • x • (∞ : P) = L • U • x • ∞ := by
  obtain ⟨γ,rfl⟩ := GammaQ.exists_sgQ m
  have : NeZero N := ⟨hN⟩
  rw [sgQ_mem_GammaQ] at m
  rw [QG.smul_infty (sgQ γ),sgQ_m,sg_a,sg_c]
  apply maneuver_coords q hN hT
  · refine ⟨γ 1 1, -γ 0 1, ?_⟩
    rw [mul_comm,neg_mul,← sub_eq_add_neg,← Matrix.det_fin_two]
    exact γ.property
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,sub_eq_zero]
    simpa using congrArg GL2.a m
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg GL2.c m
  · simpa using h

end PrimeCusp

end OAI.NumberTheory.RankCircuits.XL.Auto
