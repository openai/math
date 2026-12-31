module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Auxiliary primes for comparing cyclotomic symbols

Use Dirichlet to get a prime primitive modulo two given primes.
Also, given any q>1 and desired divisibility n, we need large primes
for which q has order a multiple of n. We prove it using a cyclotomic
value on a suitable factorial power (to avoid exceptional primes).
-/

namespace OAI.NumberTheory.Langlands.CFT.Global

open _root_.Polynomial

private theorem not_prime_power {n p : ℕ} (hp : p.Prime) (k : ℕ) :
    p^k ≠ 6*n := by
  intro e
  have two : 2 ∣ p^k := e ▸ dvd_mul_of_dvd_left (by decide) _
  have three : 3 ∣ p^k := e ▸ dvd_mul_of_dvd_left (by decide) _
  have h2 := Nat.prime_two
  have h3 : Nat.Prime 3 := by decide
  have := (Nat.prime_dvd_prime_iff_eq h2 hp).mp (h2.dvd_of_dvd_pow two)
  have := (Nat.prime_dvd_prime_iff_eq h3 hp).mp (h3.dvd_of_dvd_pow three)
  omega

private theorem prime_root {m a : ℕ} (hm : 1 < m) (ha : 1 < a) :
    ∃ p : ℕ, p.Prime ∧ (cyclotomic m (ZMod p)).IsRoot (a : ZMod p) := by
  let z := (cyclotomic m ℤ).eval (a : ℤ)
  have hz : a-1 < z.natAbs := sub_one_lt_natAbs_cyclotomic_eval hm ha.ne'
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show z.natAbs ≠ 1 by omega)
  refine ⟨p,hp,?_⟩
  let f := Int.castRingHom (ZMod p)
  rw [IsRoot, ← map_natCast f, cyclotomic.eval_apply]
  change (z : ZMod p) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.dvd_natAbs]
  exact_mod_cast hd

public theorem high_order {n q : ℕ} (hn : 0 < n) (hq : 1 < q) (C : ℕ) :
    ∃ p : ℕ, p.Prime ∧ C < p ∧ (q : ZMod p) ≠ 0 ∧
      n ∣ orderOf (q : ZMod p) ∧ n ∣ p-1 := by
  let m := 6*n
  have hm : 1 < m := by unfold m; omega
  let B := max m C
  have hB := B.factorial_pos
  obtain ⟨p,hp,hr⟩ := prime_root hm (one_lt_pow₀ hq hB.ne')
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.cast_pow] at hr
  have hq0 : (q : ZMod p) ≠ 0 := by
    have := isRoot_of_unity_of_root_cyclotomic
      (Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩) hr
    intro eq
    rw [eq, zero_pow hB.ne', zero_pow (by omega)] at this
    exact zero_ne_one this
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq0)
  have hbp : B < p := by
    by_contra! h
    have := hp.two_le
    have e := orderOf_dvd_iff_pow_eq_one.mp (hd.trans (Nat.dvd_factorial
      (by omega) (show p-1 ≤ B by omega)))
    rw [e, IsRoot, eval_one_cyclotomic_not_prime_pow not_prime_power] at hr
    exact one_ne_zero hr
  obtain ⟨hm',hc⟩ := max_lt_iff.mp hbp
  have : NeZero (m : ZMod p) :=
    ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) hm'⟩
  have ho : n ∣ orderOf (q : ZMod p) := by
    refine dvd_trans (show n ∣ m from dvd_mul_left ..) ?_
    rw [(isRoot_cyclotomic_iff.mp hr).eq_orderOf]
    exact orderOf_pow_dvd _
  exact ⟨p,hp,hc,hq0,ho,ho.trans hd⟩

private theorem generator (p : ℕ) [Fact p.Prime] :
    ∃ a : ZMod p, IsUnit a ∧ orderOf a = p-1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  exact ⟨g,g.isUnit, by rw [orderOf_units, hg, Nat.card_eq_fintype_card, ZMod.card_units]⟩

public theorem joint_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (C : ℕ) :
    ∃ r : ℕ, r.Prime ∧ C < r ∧
      orderOf (r : ZMod p) = p-1 ∧ orderOf (r : ZMod q) = q-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨a,ha,ha'⟩ := generator p
  by_cases h : p = q
  · subst q
    obtain ⟨r,hc,hr,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha C
    exact ⟨r,hr,hc,he.symm ▸ ha',he.symm ▸ ha'⟩
  obtain ⟨b,hb,hb'⟩ := generator q
  let e := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr h)
  obtain ⟨r,hc,hr,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((show IsUnit (a,b) from Prod.isUnit_iff.mpr ⟨ha,hb⟩).map e.symm) C
  have he' : e r = (a,b) := e.eq_symm_apply.mp he
  rw [map_natCast] at he'
  exact ⟨r,hr,hc,(congrArg orderOf (congrArg Prod.fst he')).trans ha',
    (congrArg orderOf (congrArg Prod.snd he')).trans hb'⟩

end OAI.NumberTheory.Langlands.CFT.Global
