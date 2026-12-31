module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Witt.Laurent.Carry
import OAI.NumberTheory.Langlands.Witt.Laurent.DigitTerm
import OAI.NumberTheory.Langlands.Witt.Laurent.PAdic

/-!
# Digit criterion for the integral crystalline ring

For the comparison with classical conventions, we construct the classical
crystalline ring using divided powers. Before completion, this is simply
a subring of Ainf[1/p], characterized by a bound on the digits of negative
index i. Here `Good p i r`, for a digit of norm r, is this condition:
the digit is divisible by (p-flat)^n for some n with v(n!) ≥ -i.
This formulation will make analytic bounds and separation easy.

We prove the ring and digit definitions coincide. Here we shift the generator
by p (use divided powers of [p-flat]); the shift equivalence comes next.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]

def Good (p : ℕ) [Fact p.Prime] (i : ℤ) (r : ℝ) : Prop :=
  ∃ n : ℕ, ‖(p : ℚ_[p]) ^ i * (n.factorial : ℚ_[p])‖ ≤ 1 ∧ r ≤ (p : ℝ)⁻¹ ^ n

lemma gtOne (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

lemma pos (p : ℕ) [Fact p.Prime] : (0 : ℝ) < p := zero_lt_one.trans (gtOne p)
lemma ne (p : ℕ) [Fact p.Prime] : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

namespace Good

variable {i j : ℤ} {r s : ℝ}

lemma mono (h : Good p i r) (hij : i ≤ j) (hs : s ≤ r) : Good p j s := by
  obtain ⟨n, hn, hr⟩ := h
  refine ⟨n, le_trans ?_ hn, hs.trans hr⟩
  rw [norm_mul, norm_mul, norm_zpow, norm_zpow, Padic.norm_p]
  exact mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right_of_le_one₀ (inv_pos.mpr (pos p))
      (inv_lt_one_of_one_lt₀ (gtOne p)).le hij) (norm_nonneg _)

lemma one : Good p 0 1 := ⟨0, by simp, by simp⟩

lemma mul (h : Good p i r) (k : Good p j s) (hs : 0 ≤ s) :
    Good p (i+j) (r*s) := by
  obtain ⟨m, hm, hr⟩ := h
  obtain ⟨n, hn, hs'⟩ := k
  refine ⟨m+n, ?_, by rw [pow_add]; exact mul_le_mul hr hs' hs (by positivity)⟩
  rw [← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul, Nat.cast_mul,
    zpow_add₀ (ne p)]
  rw [show ∀ a b c d e : ℚ_[p], a*b*(c*d*e) = c*((a*d)*(b*e)) from by intros; ring,
    norm_mul, norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans ((mul_le_of_le_one_left (norm_nonneg _) hm).trans hn)

lemma negOne : Good p (-1) ((p : ℝ)⁻¹ ^ p) := by
  refine ⟨p, ?_, le_rfl⟩
  rw [zpow_neg, zpow_one, ← Nat.mul_factorial_pred (Fact.out : p.Prime).ne_zero, Nat.cast_mul,
    inv_mul_cancel_left₀ (ne p)]
  exact IsUltrametricDist.norm_natCast_le_one _ _

lemma negNat (m : ℕ) : Good p (-m) (((p : ℝ)⁻¹ ^ p) ^ m) := by
  induction m with
  | zero => simpa using (one (p := p))
  | succ m ih =>
    rw [Nat.cast_succ, neg_add, pow_succ]
    exact ih.mul negOne (by positivity)

lemma exists_pos (p : ℕ) [Fact p.Prime] (i : ℤ) : ∃ r > 0, Good p i r := by
  have := pos p
  refine ⟨_, ?_, (negNat (-i).toNat).mono (by omega) le_rfl⟩
  positivity

lemma zero : Good p i 0 := by
  obtain ⟨r, hr, h⟩ := exists_pos p i
  exact h.mono le_rfl hr.le

end Good

variable (p)

abbrev Q := AinfQ p (Cp p)

variable {p}

def Bound (x : Q p) : Prop := ∀ i : ℤ, Good p i ‖x.digit i‖

lemma ofBound (x : AinfC p) : Bound (Laurent.of x) := by
  intro i
  rcases lt_or_ge i 0 with hi|hi
  · rw [Laurent.digit_of_neg x hi, norm_zero]
    exact Good.zero
  · exact Good.one.mono hi (Laurent.digit (Laurent.of x) i).prop

lemma Bound.add {x y : Q p} (hx : Bound x) (hy : Bound y) : Bound (x+y) := by
  intro i
  obtain ⟨j, hj, h⟩ := Laurent.exists_digit_add_le x y i
  rcases le_max_iff.mp h with h | h
  · exact (hx j).mono hj h
  · exact (hy j).mono hj h

lemma Bound.mul {x y : Q p} (hx : Bound x) (hy : Bound y) : Bound (x*y) := by
  intro i
  obtain ⟨j,k,hj,h⟩ := Laurent.exists_digit_mul_le x y i
  exact ((hx j).mul (hy k) (norm_nonneg _)).mono hj (h.trans (norm_mul_le _ _))

lemma scalar_lift (u : ℚ_[p]) (hu : ‖u‖ ≤ 1) :
    ∃ x : AinfC p, algebraMap ℚ_[p] (Q p) u = Laurent.of x := by
  let v : ℤ_[p] := ⟨u, hu⟩
  refine ⟨algebraMap ℤ_[p] (AinfC p) v, ?_⟩
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]]
  rfl

lemma scalar_bound (u : ℚ_[p]) (hu : ‖u‖ ≤ 1) :
    Bound (algebraMap ℚ_[p] (Q p) u) := by
  obtain ⟨x, hx⟩ := scalar_lift u hu
  exact hx.symm ▸ ofBound x

def integral (p : ℕ) [Fact p.Prime] : Subring (Q p) where
  carrier := {x | Bound x}
  add_mem' := Bound.add
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using ofBound (p := p) 0
  neg_mem' {x} hx := by
    change Bound x at hx
    change Bound (-x)
    simpa using (ofBound (-1)).mul hx
  mul_mem' := Bound.mul
  one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using ofBound (p := p) 1

lemma mem_integral {x : Q p} : x ∈ integral p ↔ Bound x := Iff.rfl

def dp (x : Q p) (n : ℕ) : Q p :=
  algebraMap ℚ_[p] _ (n.factorial : ℚ_[p])⁻¹ * x ^ n

lemma dp_scale (a : ℚ_[p]) (x : Q p) (n : ℕ) :
    algebraMap ℚ_[p] _ a * x ^ n =
      algebraMap ℚ_[p] _ (a * n.factorial) * dp x n := by
  rw [dp, ← mul_assoc, ← map_mul, mul_assoc a,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_one]

variable (p) in
def beta : Q p := Laurent.teich p (Tilt.pFlat p)

private lemma exists_index (n : ℕ) :
    ∃ i : ℤ, ‖(p : ℚ_[p]) ^ i * (n.factorial : ℚ_[p])‖ = 1 := by
  refine ⟨-(n.factorial : ℚ_[p]).valuation, ?_⟩
  rw [norm_mul, norm_zpow, Padic.norm_p,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr <| Nat.factorial_ne_zero n),
    inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ (pos p).ne')]

lemma dp_beta (p : ℕ) [Fact p.Prime] (n : ℕ) : Bound (dp (beta p) n) := by
  obtain ⟨i, hi⟩ := exists_index (p := p) n
  have hb : Bound (algebraMap ℚ_[p] _ ((p : ℚ_[p]) ^ i) * beta p ^ n) := by
    intro j
    rw [beta, Laurent.algebraMap_p_zpow, ← map_pow, Laurent.digit_pz_mul, Laurent.digit_teich]
    split
    · obtain rfl : j=i := by omega
      exact ⟨n, hi.le, by rw [norm_pow, Tilt.norm_pFlat]⟩
    rw [norm_zero]
    exact Good.zero
  let c := (p : ℚ_[p]) ^ i * (n.factorial : ℚ_[p])
  rw [dp_scale] at hb
  have hc := (scalar_bound c⁻¹ (by rw [norm_inv, hi, inv_one])).mul hb
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (show c ≠ 0 from
    norm_ne_zero_iff.mp (by rw [hi]; exact one_ne_zero)), map_one, one_mul] at hc

private lemma exists_div (x : unitBall (Tilt p (Cp p))) (n : ℕ)
    (h : ‖x‖ ≤ (p : ℝ)⁻¹ ^ n) : (Tilt.pFlat p)^n ∣ x := by
  let y := ((Tilt.pFlat p)^n).val
  have hy : ‖y‖ = (p : ℝ)⁻¹ ^ n := by
    change ‖(Tilt.pFlat p)^n‖ = _
    rw [norm_pow, Tilt.norm_pFlat]
  have h0 : 0 < ‖y‖ := hy.symm ▸ pow_pos (inv_pos.mpr (pos p)) n
  refine ⟨⟨x.val/y, ?_⟩, Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.mp h0)).symm⟩
  change ‖_ / y‖ ≤ 1
  rw [norm_div, div_le_one h0, hy]
  exact h

lemma integral_le (S : Subring (Q p)) (ha : ∀ x : AinfC p, Laurent.of x ∈ S)
    (hb : ∀ n, dp (beta p) n ∈ S) :
    integral p ≤ S := by
  intro x hx
  obtain ⟨s, hs⟩ := Laurent.exists_fil_sub_sum_digitTerm x 0
  obtain ⟨y, hy⟩ := Laurent.fil_zero_iff.mp hs
  rw [← eq_sub_iff_add_eq.mp hy]
  refine S.add_mem (ha y) (S.sum_mem fun i _ => ?_)
  obtain ⟨n, hn, hd⟩ := hx i
  obtain ⟨z, hz⟩ := exists_div _ n hd
  obtain ⟨u, hu⟩ := scalar_lift _ hn
  rw [Laurent.digitTerm, hz, map_mul, map_pow, ← mul_assoc, ← Laurent.algebraMap_p_zpow,
    dp_scale, hu]
  exact S.mul_mem (S.mul_mem (ha u) (hb n)) (ha (WittVector.teichmuller p z))

end OAI.NumberTheory.Langlands.Period.Classic
