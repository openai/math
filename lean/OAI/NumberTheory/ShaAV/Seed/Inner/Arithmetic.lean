module

public import OAI.NumberTheory.RankCircuits.Mist.Absolute
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Arithmetic for a large local orbit

The two arithmetic ingredients of the Eisenstein construction used in place of
forcing complete transitivity. At a fixed good prime, take a local system
`X_i^(n i) ≈ c`, with `c` a uniformizer. We can choose exponents near desired
multiples that are pairwise coprime and prime to the residue characteristic.
A solution whose coordinate absolute values match those exact powers must have
field degree at least the product.

Thus, once the patch can be prescribed and a solution lifted, even one such local
solution yields a Galois orbit of large size. This file is independent of the
ambient variety. For the univariate inspiration (forcing a large orbit using a
uniformizer), see `ShaFiniteness.Seed.Eisenstein`.
-/

@[expose] public section
namespace SAV.Inner

variable {ι : Type*} [Fintype ι]

section Coprime

private theorem primes_gt (B : ℕ) :
    ∃ r : ι → ℕ, Function.Injective r ∧ (∀ i, (r i).Prime) ∧ ∀ i, B < r i := by
  obtain ⟨t, ht⟩ := Countable.exists_injective_nat ι
  have h := Nat.nth_strictMono Nat.infinite_setOf_prime
  refine ⟨fun i => Nat.nth Nat.Prime (B + 1 + t i), fun i j hij => ?_,
    fun _ => Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _, fun i => ?_⟩
  · exact ht (Nat.add_left_cancel (h.injective hij))
  · exact (show B < B + 1 + t i by omega).trans_le (h.id_le _)

/-- If a determinant has fixed size, a common factor of two linear values divides
that size, hence the input (chosen to contain all bounded factors). -/
private theorem det_dvd {b₁ b₂ r₁ r₂ B M d : ℕ}
    (hlt : r₂ * b₁ < r₁ * b₂) (hB : r₁ * b₂ ≤ B)
    (hM : B.factorial ∣ M) (h₁ : d ∣ b₁ * M + r₁) (h₂ : d ∣ b₂ * M + r₂) :
    d ∣ M := by
  have h := Nat.dvd_sub (dvd_mul_of_dvd_left h₁ b₂) (dvd_mul_of_dvd_left h₂ b₁)
  rw [add_mul, add_mul, show b₂ * M * b₁ = b₁ * M * b₂ by ac_rfl,
    Nat.add_sub_add_left] at h
  exact h.trans ((Nat.dvd_factorial (by omega) (by omega)).trans hM)

/-- Given positive integers `b i` and a prime `q`, one may choose pairwise coprime,
prime-to-`q` exponents just below `b i * L`, uniformly for large `L`. -/
theorem exponents (b : ι → ℕ) (hb : ∀ i, 0 < b i) (q : ℕ) (hq : q.Prime) :
    ∃ C : ℕ, ∀ L : ℕ, C ≤ L → ∃ n : ι → ℕ, (∀ i, 0 < n i) ∧
      (∀ i, ¬ q ∣ n i) ∧ Pairwise (fun i j => (n i).Coprime (n j)) ∧
      (∀ i, n i ≤ b i * L) ∧ ∀ i, b i * (L - C) ≤ n i := by
  -- Use linear polynomials with distinct prime offsets.
  let B := Finset.univ.sup b
  obtain ⟨r, rinj, rp, rbig⟩ := primes_gt (ι := ι) (max B q)
  let R := Finset.univ.sup r
  let T := max (R * B) q
  let D := T.factorial
  have hD : 0 < D := Nat.factorial_pos _
  have rb i : b i ≤ B := Finset.le_sup (Finset.mem_univ i)
  have rr i : r i ≤ R := Finset.le_sup (Finset.mem_univ i)
  have rT i j : r i * b j ≤ T :=
    (Nat.mul_le_mul (rr i) (rb j)).trans (le_max_left ..)
  refine ⟨R + D, fun L hL => ?_⟩
  -- Round to a multiple of D so pairwise determinants divide M.
  let M := D * ((L - R) / D)
  have hM : D ∣ M := dvd_mul_right ..
  have hadd : (L - R) % D + M = L - R := Nat.mod_add_div ..
  let n i := b i * M + r i
  have dr {d : ℕ} {i} (hd : d ∣ M) (hi : d ∣ n i) : d ∣ r i :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hd _)).mp hi
  refine ⟨n, fun i => Nat.add_pos_right _ (rp i).pos, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h : q ∣ M := (Nat.dvd_factorial hq.pos (le_max_right ..)).trans hM
    exact ((le_max_right ..).trans_lt (rbig i)).ne
      ((Nat.prime_dvd_prime_iff_eq hq (rp i)).mp (dr h hi))
  · intro i j hij
    have hc := (Nat.coprime_primes (rp i) (rp j)).mpr (rinj.ne hij)
    have hne : r i * b j ≠ r j * b i := by
      intro he
      have hd : r i ∣ r j * b i := he ▸ dvd_mul_right ..
      have hb' : b i < r i := (rb i).trans_lt ((le_max_left ..).trans_lt (rbig i))
      exact Nat.not_dvd_of_pos_of_lt (hb i) hb' (hc.dvd_of_dvd_mul_left hd)
    have hi := Nat.gcd_dvd_left (n i) (n j)
    have hj := Nat.gcd_dvd_right (n i) (n j)
    have h : (n i).gcd (n j) ∣ M := by
      rcases hne.lt_or_gt with h | h
      · exact det_dvd h (rT ..) hM hj hi
      · exact det_dvd h (rT ..) hM hi hj
    exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dr h hi) (dr h hj))
  · intro i
    calc
      n i ≤ b i * M + b i * R := Nat.add_le_add_left
        ((rr i).trans (Nat.le_mul_of_pos_left R (hb i))) _
      _ = b i * (M + R) := (mul_add ..).symm
      _ ≤ b i * L := Nat.mul_le_mul_left _ (by omega)
  · intro i
    have := Nat.mod_lt (L - R) hD
    exact (Nat.mul_le_mul_left _ (show L - (R + D) ≤ M by omega)).trans (Nat.le_add_right ..)

end Coprime

section Degree

variable {K H : Type*} [Field K] [Field H] [Algebra K H]

private theorem root_mul (v : AbsoluteValue H ℝ) {r : ℝ} (hr : r ≠ 0)
    {a b : ℕ} (h : a.Coprime b)
    {x y : H} (hx : v x ^ a = r) (hy : v y ^ b = r) :
    ∃ z : H, v z ^ (a * b) = r := by
  have pow_z (c : ℝ) (m n : ℕ) (s : ℤ) :
      (c ^ s) ^ (m * n) = (c ^ n) ^ ((m : ℤ) * s) := by
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_mul,
        ← zpow_natCast c n, ← zpow_mul]
    congr 1
    ring
  refine ⟨y ^ a.gcdA b * x ^ a.gcdB b, ?_⟩
  rw [map_mul, map_zpow₀, map_zpow₀, mul_pow, pow_z, hy, mul_comm a b, pow_z,
    hx, ← zpow_add₀ hr, ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one, zpow_one]

/-- If `v z` has valuation with denominator `N` because its `N`th power
is an immediate predecessor of 1 over the base field, then the first
`N` powers of `z` are linearly independent: in any nontrivial linear
combination, the max magnitude cannot tie. -/
private theorem root_indep
    (v : AbsoluteValue H ℝ) (hna : IsNonarchimedean v)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (gap : ∀ c : K, v (algebraMap K H c) < 1 → v (algebraMap K H c) ≤ r)
    {z : H} {N : ℕ} (hz : v z ^ N = r) :
    LinearIndependent K (fun i : Fin N => z ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro a hs k
  by_contra hk
  have hN : N ≠ 0 := Nat.ne_zero_of_lt k.isLt
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hN] at hz
    exact hr.ne hz
  have hvz := v.pos hz0
  have hvz' : v z < 1 := lt_of_not_ge fun h =>
    hr'.not_ge ((one_le_pow₀ h).trans_eq hz)
  let f i := a i • z ^ i.val
  change ∑ i, f i = 0 at hs
  have untied {i j : Fin N} (h : i < j) (hpos : 0 < v (f i)) : v (f i) ≠ v (f j) := by
    intro he
    have hval : v z ^ j.val < v z ^ i.val :=
      pow_lt_pow_right_of_lt_one₀ hvz hvz' h
    have hj : r < v z ^ j.val :=
      hz ▸ pow_lt_pow_right_of_lt_one₀ hvz hvz' j.isLt
    have hi : v z ^ i.val ≤ 1 := pow_le_one₀ hvz.le hvz'.le
    have := gap (a i / a j)
    rw [map_div₀] at this
    simp only [f, Algebra.smul_def, map_mul, map_pow] at hpos he
    mist only [this, hi, hj, hr, hval, hpos, he]
  obtain ⟨i, hi, himax⟩ :=
    Finset.univ.exists_max_image (fun i => v (f i)) ⟨k, Finset.mem_univ k⟩
  have hp : 0 < v (f i) :=
    (v.pos (smul_ne_zero hk (pow_ne_zero _ hz0))).trans_le (himax k (Finset.mem_univ k))
  suffices v (∑ j, f j) = v (f i) by
    rw [hs, map_zero] at this
    exact hp.ne this
  apply hna.apply_sum_eq_of_lt f v.map_neg hi
  intro j hj hji
  refine (himax j hj).lt_of_ne fun he => ?_
  rcases hji.lt_or_gt with h | h
  · exact untied h (he.symm ▸ hp) he
  · exact untied h hp he.symm

/-- If the absolute value `v c` is an immediate predecessor of 1 over the base
field, and becomes an `n i`-th power upstairs for every `i`, with pairwise coprime
exponents, the field degree is at least their product. -/
theorem degree_bound [FiniteDimensional K H]
    (v : AbsoluteValue H ℝ) (hna : IsNonarchimedean v)
    (c : H) (hc : 0 < v c) (hc' : v c < 1)
    (gap : ∀ a : K, v (algebraMap K H a) < 1 → v (algebraMap K H a) ≤ v c)
    (n : ι → ℕ) (h : Pairwise fun i j => (n i).Coprime (n j))
    (roots : ∀ i, ∃ y : H, v y ^ n i = v c) :
    ∏ i, n i ≤ Module.finrank K H := by
  have step (s : Finset ι) : ∃ z : H, v z ^ (∏ i ∈ s, n i) = v c := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨c, by simp⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      obtain ⟨z, hz⟩ := ih
      obtain ⟨y, hy⟩ := roots i
      exact root_mul v hc.ne'
        (Nat.Coprime.prod_right (fun j hj => h (ne_of_mem_of_not_mem hj hi).symm)) hy hz
  obtain ⟨z, hz⟩ := step Finset.univ
  simpa using (root_indep v hna hc hc' gap hz).fintype_card_le_finrank

end Degree
end SAV.Inner
