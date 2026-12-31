module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.RingTheory.PowerSeries.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Panel top-degree calculation

In a commutative algebra with classes `x i` nilpotent through dimension `d i`, compute
the top class of the exponential of an arbitrary linear combination, also with monomial
insertions. Then apply to volume and the weighted formula of Paper 4 `vol:sum`.
This is algebraic; formulas realizing classes geometrically are separate.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

open Finset

variable {K R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]

section Top

variable {ι : Type*} [Fintype ι]

/-- Top exponent of polarization with class insertions. -/
lemma panel_top_class {x : ι → R} {d a : ι → ℕ}
    (hnil : ∀ i, x i ^ (d i + 1) = 0) (ha : ∀ i, a i ≤ d i) (H : ι → K)
    {m : ℕ} (hm : ∑ i, (d i - a i) = m) :
    ((m.factorial : K)⁻¹ • (∑ i, H i • x i) ^ m) * ∏ i, x i ^ a i =
      (∏ i, H i ^ (d i - a i) / (d i - a i).factorial) • ∏ i, x i ^ d i := by
  classical
  rw [smul_mul_assoc, sum_pow_eq_sum_piAntidiag, sum_mul]
  let e : ι → ℕ := fun i => d i - a i
  have he : e ∈ univ.piAntidiag m := mem_piAntidiag.mpr ⟨hm, fun _ _ => mem_univ _⟩
  rw [sum_eq_single_of_mem e he]
  · have hcast : ((m.factorial : K)⁻¹ * Nat.multinomial univ e) =
        (∏ i, ((e i).factorial : K))⁻¹ := by
      have hne : (∏ i, ((e i).factorial : K)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
        Nat.cast_ne_zero.mpr (e i).factorial_ne_zero
      apply mul_right_cancel₀ hne
      rw [inv_mul_cancel₀ hne, mul_assoc, mul_comm (Nat.multinomial univ e : K),
        ← Nat.cast_prod, ← Nat.cast_mul, Nat.multinomial_spec, show univ.sum e = m from hm,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
    rw [mul_assoc, ← prod_mul_distrib]
    simp only [smul_pow, smul_mul_assoc, ← pow_add, show ∀ i, e i + a i = d i from
      fun i => Nat.sub_add_cancel (ha i)]
    simp only [Algebra.smul_def, prod_mul_distrib, ← map_prod]
    rw [← mul_assoc, ← map_natCast (algebraMap K R) (Nat.multinomial univ e),
      ← map_mul, hcast, ← mul_assoc, ← map_mul, mul_comm _ (∏ i, H i ^ e i),
      ← div_eq_mul_inv, prod_div_distrib]
  · intro b hb hne
    obtain ⟨i, hi⟩ : ∃ i, e i < b i := by
      by_contra! hh
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have : univ.sum b < univ.sum e := sum_lt_sum (fun i _ => hh i)
        ⟨i, mem_univ _, (hh i).lt_of_ne hi⟩
      exact this.ne ((mem_piAntidiag.mp hb).1.trans hm.symm)
    have hz : x i ^ (b i + a i) = 0 := pow_eq_zero_of_le (by unfold e at hi; omega) (hnil i)
    rw [mul_assoc, ← prod_mul_distrib, prod_eq_zero (mem_univ i), mul_zero]
    rw [smul_pow, smul_mul_assoc, ← pow_add, hz, smul_zero]

end Top

variable {Leg : Type} [Fintype Leg] (c : ClockData Leg)
variable {x : c.Panel → R}

lemma volume_top (hnil : ∀ i, x i ^ (c.dim i + 1) = 0) (H : c.Panel → K) :
    (c.totalDim.factorial : K)⁻¹ • (∑ i, H i • x i) ^ c.totalDim =
      c.volume H • ∏ i, x i ^ c.dim i := by
  simpa [volume] using panel_top_class hnil (a := fun _ => 0) (fun _ => Nat.zero_le _) H
    (m := c.totalDim) (by simp only [Nat.sub_zero, totalDim])

open PowerSeries

lemma segre_coeff (n : ℕ) (x : R) {s : PowerSeries R}
    (h : s * (1 + C x * X) ^ (n + 1) = 1) (a : ℕ) :
    coeff a s = ((-1) ^ a * (n + a).choose a) * x ^ a := by
  induction a generalizing n s with
  | zero => simpa using congrArg constantCoeff h
  | succ a ih =>
    induction n generalizing s with
    | zero =>
      have hg := h
      rw [Nat.zero_add, pow_one] at hg
      have e := congrArg (coeff (a + 1)) hg
      rw [mul_add, mul_one, ← mul_assoc, map_add, coeff_succ_mul_X, coeff_mul_C, ih _ h,
        coeff_one, ite_eq_right a.succ_ne_zero, ← eq_sub_iff_add_eq] at e
      rw [e]
      simp only [zero_add, Nat.choose_self, Nat.cast_one, pow_succ]
      ring
    | succ n ih' =>
      have hg : (s * (1 + C x * X)) * (1 + C x * X) ^ (n + 1) = 1 := by
        rw [mul_assoc, ← pow_succ', h]
      have e := ih' hg
      rw [mul_add, mul_one, ← mul_assoc, map_add, coeff_succ_mul_X, coeff_mul_C, ih _ h,
        ← eq_sub_iff_add_eq] at e
      rw [e, show n + 1 + (a + 1) = (n + (a + 1)) + 1 by omega,
        show n + 1 + a = n + (a + 1) by omega, Nat.choose_succ_succ (n + (a + 1)), Nat.cast_add]
      simp only [pow_succ]
      ring

lemma sum_panels [DecidableEq c.Panel] {A : Type*} [AddCommMonoid A]
    (f : ℕ → (c.Panel → ℕ) → A)
    (h : ∀ q a i, c.dim i < a i → f q a = 0) :
    ∑ q ∈ range (c.totalDim + 1), ∑ a ∈ univ.piAntidiag q, f q a =
      ∑ a : c.ContactIndex, f (c.ctOrder a) (fun i => (a i).val) := by
  classical
  rw [sum_sigma',
    ← sum_filter_of_ne (p := fun a => ∀ i, a.2 i ≤ c.dim i)]
  · symm
    refine sum_bij' (fun a _ => ⟨c.ctOrder a, fun i => (a i).val⟩)
      (fun a ha i => ⟨a.2 i, Nat.lt_succ_of_le ((mem_filter.mp ha).2 i)⟩) ?_
      (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
    · intro a _
      exact mem_filter.mpr ⟨mem_sigma.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (c.ctOrder_le a)),
        mem_piAntidiag.mpr ⟨rfl, fun _ _ => mem_univ _⟩⟩,
        fun i => Nat.le_of_lt_succ (a i).isLt⟩
    · rintro ⟨q, a⟩ hq
      obtain rfl : univ.sum a = q :=
        (mem_piAntidiag.mp (mem_sigma.mp (mem_filter.mp hq).1).2).1
      rfl
  · intro a _ hne i
    exact le_of_not_gt (fun hi => hne (h _ _ i hi))

/-- `vol:sum` substitution before integration for a panel algebra model as in
`panel_top_class`. Segre relation assumed. -/
theorem contact_top [DecidableEq c.Panel] (hnil : ∀ i, x i ^ (c.dim i + 1) = 0)
    {s : c.Panel → ℕ → R}
    (hs : ∀ i, PowerSeries.mk (s i) * (1 + C (x i) * X) ^ (c.dim i + 1) = 1)
    (H w : c.Panel → K) (j : K) :
    ∑ q ∈ range (c.totalDim + 1), ∑ a ∈ univ.piAntidiag q,
        (((c.totalDim + q).factorial : K)⁻¹ • j ^ (c.totalDim + q) *
          ∏ i, (w i)⁻¹ ^ (c.dim i + a i)) •
        (((c.totalDim - q).factorial : K)⁻¹ •
          (∑ i, H i • x i) ^ (c.totalDim - q) * ∏ i, s i (a i)) =
      c.contact w H j • ∏ i, x i ^ c.dim i := by
  have ss (i a) : s i a =
      algebraMap K R ((-1) ^ a * (c.dim i + a).choose a) * x i ^ a := by
    simpa using segre_coeff _ _ (hs i) a
  rw [c.sum_panels, contact_eq, sum_smul]
  swap
  · intro q a i hi
    rw [prod_eq_zero (f := fun k => s k (a k)) (mem_univ i), mul_zero, smul_zero]
    rw [ss, pow_eq_zero_of_le hi (hnil i), mul_zero]
  apply sum_congr rfl
  intro a _
  simp_rw [ss]
  rw [prod_mul_distrib, ← map_prod, mul_left_comm _ (algebraMap K R _)]
  have ha (i) : (a i).val ≤ c.dim i := Nat.le_of_lt_succ (a i).isLt
  have hm := (Nat.sub_eq_of_eq_add' (c.ctOrder_add a).symm).symm
  rw [panel_top_class hnil ha H hm, ← Algebra.smul_def, smul_smul, smul_smul]
  congr 1
  simp only [ctCoeff, ctPanel, prod_mul_distrib, smul_eq_mul]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
