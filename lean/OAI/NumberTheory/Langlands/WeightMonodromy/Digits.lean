module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Ink

/-!
# Digit widths and scalar factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

namespace Thick

open Filter Topology

variable {δ ε : Digits}

@[simp] lemma Digits.total_zero : Digits.total 0 = 0 := by simp [total]

@[simp] lemma Digits.total_single (q : Nat.Primes) (w : ℝ) :
    Digits.total (.single q w) = w :=
  Finsupp.sum_single_index rfl

@[simp] lemma Digits.total_add (δ ε : Digits) :
    Digits.total (δ + ε) = δ.total + ε.total :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma Digits.total_nonneg (h : 0 ≤ δ) : 0 ≤ δ.total :=
  Finsupp.sum_nonneg (fun q _ => h q)

lemma Digits.total_mono (h : δ ≤ ε) : δ.total ≤ ε.total := by
  have hn := Digits.total_nonneg (sub_nonneg.mpr h)
  calc
    _ ≤ Digits.total (ε - δ) + δ.total := le_add_of_nonneg_left hn
    _ = _ := by rw [← Digits.total_add, sub_add_cancel]

lemma Digits.le_total (h : 0 ≤ δ) (q : Nat.Primes) : δ q ≤ δ.total := by
  rw [← total_single q (δ q)]
  apply Digits.total_mono
  intro r
  by_cases e : r = q
  · simp [e]
  simpa [e] using h r

lemma Digits.total_sup_single (h : 0 ≤ δ) (q : Nat.Primes) (w : ℝ) :
    Digits.total (δ ⊔ Finsupp.single q w) = δ.total + max (w - δ q) 0 := by
  have e : δ ⊔ Finsupp.single q w = δ + Finsupp.single q (max (w - δ q) 0) := by
    ext r
    rw [Finsupp.sup_apply, Finsupp.add_apply]
    by_cases e : r = q
    · subst r
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same, add_max, add_sub_cancel, add_zero]
      exact max_comm ..
    · rw [Finsupp.single_eq_of_ne e, Finsupp.single_eq_of_ne e, add_zero]
      exact max_eq_left (h r)
  rw [e, Digits.total_add, Digits.total_single]

lemma tileDepth_mono (q : Nat.Primes) {w w' : ℝ} (h : w ≤ w') (j : ℕ) :
    tileDepth q w j ≤ tileDepth q w' j :=
  steps_mono (div_le_div_of_nonneg_right h (pos_log_prime q).le) j

@[simp] lemma tileDepth_zero (q : Nat.Primes) (j : ℕ) : tileDepth q 0 j = 0 := by
  simp [tileDepth]

lemma tileModulus_dvd (q : Nat.Primes) {w w' : ℝ} (h : w ≤ w') (j : ℕ) :
    (tileModulus q w j : ℕ) ∣ (tileModulus q w' j : ℕ) :=
  pow_dvd_pow _ (tileDepth_mono q h j)

@[simp] lemma tileModulus_zero (q : Nat.Primes) (j : ℕ) : tileModulus q 0 j = 1 := by
  apply Subtype.ext
  simp [tileModulus]

namespace Digits

variable (δ)

lemma factor_pos (j : ℕ) : 0 < δ.factor j :=
  Finset.prod_pos (fun _ _ => (tileModulus _ _ _).pos)

@[simp] lemma factor_zero (j : ℕ) : factor 0 j = 1 := by simp [factor]

@[simp] lemma factor_single (q : Nat.Primes) (w : ℝ) (j : ℕ) :
    factor (.single q w) j = tileModulus q w j :=
  Finsupp.prod_single_index (h := fun p u => (tileModulus p u j : ℕ)) (by simp)

lemma factor_split (q : Nat.Primes) (j : ℕ) :
    ∃ n : ℕ, Nat.Coprime q n ∧ δ.factor j = (tileModulus q (δ q) j : ℕ) * n := by
  let f (r : Nat.Primes) := (tileModulus r (δ r) j : ℕ)
  refine ⟨∏ r ∈ δ.support.erase q, f r, ?_, ?_⟩
  · exact Nat.coprime_prod_right_iff.mpr fun r hr =>
      Nat.Coprime.pow_right _ ((Nat.coprime_primes q.prop r.prop).mpr
        fun e => (Finset.mem_erase.mp hr).1 (Subtype.ext e.symm))
  · by_cases h : q ∈ δ.support
    · exact (Finset.mul_prod_erase _ f h).symm
    · rw [Finset.erase_eq_of_notMem h, Finsupp.notMem_support_iff.mp h]
      simp [factor, f]

lemma tileModulus_dvd_factor (q : Nat.Primes) (j : ℕ) :
    (tileModulus q (δ q) j : ℕ) ∣ δ.factor j := by
  obtain ⟨n, _, e⟩ := δ.factor_split q j
  exact ⟨n, e⟩

variable {δ}

lemma coprime_factor {q : Nat.Primes} (h : δ q = 0) (j : ℕ) : Nat.Coprime q (δ.factor j) := by
  obtain ⟨n, hn, e⟩ := δ.factor_split q j
  simpa [e, h] using hn

lemma tendsto_factor (h : 0 ≤ δ) :
    Tendsto (fun j => Real.log (δ.factor j) / N j) U.f (𝓝 δ.total) := by
  have each (q) : Tendsto (fun j => Real.log (tileModulus q (δ q) j : ℕ) / N j)
      U.f (𝓝 (δ q)) := by
    simpa only [max_eq_left (show 0 ≤ δ q from h q)] using tendsto_tileModulus q (δ q)
  refine (tendsto_finsetSum δ.support (fun q _ => each q)).congr' ?_
  refine Eventually.of_forall fun j => ?_
  dsimp only
  rw [factor, Nat.cast_prod, Real.log_prod, Finset.sum_div]
  exact fun _ _ => Nat.cast_ne_zero.mpr (tileModulus _ _ _).pos.ne'

end Digits

lemma tileDepth_add_le (q : Nat.Primes) (a b : ℝ) (j : ℕ) :
    tileDepth q (a + b) j ≤ tileDepth q a j + tileDepth q b j + 1 := by
  rw [← Nat.lt_succ_iff]
  apply (Nat.floor_lt' (by omega)).mpr
  push_cast
  rw [add_div, add_mul]
  exact (add_lt_add (lt_steps_add_one _ _) (lt_steps_add_one _ _)).trans_eq (by
    unfold tileDepth; ring)

lemma tileModulus_dvd_shift (δ : Digits) (q : Nat.Primes) (w : ℝ) (j : ℕ) :
    (tileModulus q w j : ℕ) ∣
      (tileModulus q (w - δ q) j : ℕ) * ((q : ℕ) * δ.factor j) := by
  have h := tileDepth_add_le q (w - δ q) (δ q) j
  rw [sub_add_cancel] at h
  refine (pow_dvd_pow q.val h).trans ?_
  rw [pow_succ, pow_add, mul_assoc, mul_comm _ q.val]
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (δ.tileModulus_dvd_factor q j))

end Thick

namespace Fold.Desk.Cut

open Thick

variable {D D' : ℝ} {δ : Digits}

lemma le_width (h : Cut D D' δ) : D' ≤ D :=
  (le_add_of_nonneg_right (Digits.total_nonneg h.widths)).trans h.le

lemma nonneg_left (h : Cut D D' δ) : 0 ≤ D := h.nonneg.trans h.le_width

lemma zero (h : 0 ≤ D') (le : D' ≤ D) : Cut D D' 0 :=
  ⟨h, le_rfl, by simpa⟩

lemma exact (h : 0 ≤ D') (hδ : 0 ≤ δ) : Cut (D' + δ.total) D' δ :=
  ⟨h, hδ, le_rfl⟩

end Fold.Desk.Cut
end OAI.NumberTheory.Langlands.WeightMonodromy
