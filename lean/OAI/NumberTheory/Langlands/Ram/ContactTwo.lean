module

public import OAI.NumberTheory.Langlands.Ram.Contact
public import OAI.NumberTheory.Langlands.PadicIndices
import Mathlib.FieldTheory.Fixed

/-!
# Contact bound for finite-order automorphisms

In particular strictly below 2 over ℚp (in ℚp depth units).
For a nonidentity τ of prime order q, pick x with τx − x = y
of depth in [0,1). The q conjugates of y sum to zero and are
close to y through depth contact τ. Thus qy has at least this
depth.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

variable {K L}

omit [LocalFld L] [IsUltrametricDist L] in
private theorem moved {τ : Gal(L/K)} (h : τ ≠ 1) :
    ∃ (x : L) (d : ℝ), 0 ≤ d ∧ d < 1 ∧ depth K (τ x - x) = d := by
  obtain ⟨x,hx⟩ : ∃ x, τ x ≠ x := by
    by_contra! hz
    exact h (AlgEquiv.ext hz)
  cases e : depth K (τ x - x) with
  | top => exact False.elim (hx (sub_eq_zero.mp ((depth_eq_top K).mp e)))
  | coe d =>
    let s : K := (uniformizer K : K)^(-⌊d⌋)
    have hs : s ≠ 0 := zpow_ne_zero _ (uniformizer K).ne_zero
    refine ⟨algebraMap K L s * x, d - ⌊d⌋, sub_nonneg.mpr (Int.floor_le d),
      sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one d), ?_⟩
    rw [map_mul, τ.commutes, ← mul_sub, depth_mul, depth_algebraMap,
      e, depth_eq_ordInt hs]
    dsimp only [s]
    rw [ordInt_zpow, ordInt_uniformizer, mul_one, Int.cast_neg,
      ← WithTop.coe_add, sub_eq_neg_add]

theorem contact_le_pow (τ : Gal(L/K)) (n : ℕ) : contact τ ≤ contact (τ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (le_min ih le_rfl).trans (min_le_contact_mul _ _)

private theorem sum_bound (τ : Gal(L/K)) (x : L) (hx : ‖τ x - x‖ ≤ 1) (n : ℕ) :
    contact τ ≤ depth K ((τ ^ n) x - x - n * (τ x - x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : (τ ^ (n+1)) x - x - ↑(n+1 : ℕ) * (τ x - x) =
        ((τ ^ n) x - x - n * (τ x - x)) + ((τ ^ n) (τ x - x) - (τ x - x)) := by
      rw [pow_succ, AlgEquiv.mul_apply, Nat.cast_add, Nat.cast_one, map_sub]
      ring
    rw [eq]
    apply le_trans _ (min_le_depth_add _ _ _)
    exact le_min ih ((contact_le_pow τ n).trans (contact_le_depth _ ⟨_,hx⟩))

theorem contactR_lt_ord_succ {τ : Gal(L/K)} (h : τ ≠ 1) (q : ℕ)
    (hq : (q : K) ≠ 0) (he : τ ^ q = 1) :
    contactR τ < (ordInt (q : K) : ℝ) + 1 := by
  obtain ⟨x,d,lo,hi,e⟩ := moved h
  have hx : ‖τ x - x‖ ≤ 1 := by rwa [← depth_nonneg K, e, WithTop.coe_nonneg]
  have t := sum_bound τ x hx q
  rw [he] at t
  change contact τ ≤ depth K (x - x - _) at t
  rw [← coe_contactR h, sub_self, zero_sub, depth_neg, depth_mul, e,
    ← map_natCast (algebraMap K L), depth_algebraMap, depth_eq_ordInt hq,
    ← WithTop.coe_add, WithTop.coe_le_coe] at t
  exact t.trans_lt (by gcongr)

variable {p : ℕ} [hp : Fact p.Prime]
  [Algebra ℚ_[p] L] [NormSMulClass ℚ_[p] L]

private theorem qord {q : ℕ} (hq : q.Prime) :
    (ordInt (q : ℚ_[p]) : ℝ) ≤ 1 := by
  have hn : (q : ℚ_[p]) ≠ 0 := by exact_mod_cast hq.ne_zero
  have e := (coe_ordInt hn).trans (ord_padic p hn)
  rw [WithTop.coe_eq_coe, Padic.valuation_natCast] at e
  rw [e]
  by_cases h : p ∣ q
  · have : p = q := (Nat.prime_dvd_prime_iff_eq hp.out hq).mp h
    subst q; simp
  · simp [padicValNat.eq_zero_of_not_dvd h]

theorem contactR_lt_two (σ : Gal(L/ℚ_[p])) : contactR σ < 2 := by
  by_cases h : σ = 1
  · rw [h, contactR_one]; norm_num
  have _fd := LocalFld.finiteDimensional ℚ_[p] L
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp h)
  have : Fact q.Prime := ⟨hq⟩
  let τ := σ ^ (orderOf σ / q)
  have e : orderOf τ = q := orderOf_pow_orderOf_div (orderOf_pos σ).ne' hd
  obtain ⟨he,ht⟩ := orderOf_eq_prime_iff.mp e
  have le := contact_le_pow σ (orderOf σ / q)
  rw [← coe_contactR h, ← coe_contactR ht, WithTop.coe_le_coe] at le
  exact (le.trans_lt (contactR_lt_ord_succ ht q (by exact_mod_cast hq.ne_zero) he)).trans_le
    (by rw [show (2:ℝ) = 1 + 1 by norm_num]; gcongr; exact qord hq)

theorem contactR_le_two (σ : Gal(L/ℚ_[p])) : contactR σ ≤ 2 :=
  (contactR_lt_two σ).le
