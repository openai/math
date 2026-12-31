module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.SummitCore

/-!
# Growth bounds in the height certificate
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit

open ArithmeticGeometry.Langlands
open Real

variable {d : ℕ}

private lemma iterate (x : ℝ) (j : ℕ) :
    x + j ≤ exp^[j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ,← add_assoc]
    exact (add_le_add_left ih _).trans (add_one_le_exp _)

private lemma iter_mul (x : ℝ) (p : 1 ≤ x) (j : ℕ) :
    j * x ≤ exp^[j+1] x := by
  rw [Function.iterate_succ_apply']
  calc
    _ ≤ exp j * exp x := by
      have : 0 ≤ x := by linarith
      gcongr
      · linarith [add_one_le_exp (j:ℝ)]
      · linarith [add_one_le_exp x]
    _ = exp (x + j) := by rw [← exp_add,add_comm]
    _ ≤ _ := exp_le_exp.mpr (iterate x j)

lemma shift_iterate (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ exp^[n] 1)
    {j : ℕ} (le : j ≤ d) :
    j * x ≤ exp^[n+d+1] 1 := by
  rw [show n+d+1=d+1+n by omega,Function.iterate_add_apply]
  exact (mul_le_mul (by exact_mod_cast le) h hx (Nat.cast_nonneg _)).trans
    (iter_mul _ (by linarith [iterate 1 n]) _)

lemma log_p_pos (p : Nat.Primes) : 0 < log p.val :=
  log_pos (by exact_mod_cast p.property.one_lt)

variable (d) {C : ℝ}

/-- Absorb dimension factors at power 1.01. -/
lemma growth (p : 0 < C) :
    ∃ B, 0 < B ∧ ∀ q : Nat.Primes, ∃ R : ℝ, 1 ≤ R ∧
      (∀ j, j ≤ d → exp (C * Pack.tau q j ^ (1.01 : ℝ)) ≤ R) ∧
      R^d ≤ exp (heightBound B q) := by
  let D := C * d ^ (1.01 : ℝ)
  have : 0 ≤ D := by unfold D; positivity
  refine ⟨d*D + 1,by positivity, fun q => ?_⟩
  have x := log_p_pos q
  refine ⟨exp (heightBound D q), one_le_exp (by unfold heightBound; positivity),?_,?_⟩
  · intro j le
    rw [exp_le_exp]
    change C * (j * log q.val)^(1.01 : ℝ) ≤ _
    rw [Real.mul_rpow (Nat.cast_nonneg _) x.le]
    unfold heightBound D
    rw [← mul_assoc]
    gcongr
  · rw [← exp_nat_mul,exp_le_exp]
    unfold heightBound
    rw [← mul_assoc]
    gcongr
    linarith

/-- Absorb dimension and shift in the exponential tower estimate. -/
lemma sharp (p : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (q : Nat.Primes) (n : ℕ), ∃ R : ℝ, 1 ≤ R ∧
      (∀ j, j ≤ d → exp (C^(n+d+1+1) * Pack.tau q j) ≤ R) ∧
      R^d ≤ exp (B^(n+1) * log q.val) := by
  let A := d * C^(d+1) * d + 1
  have : 1 ≤ A := by unfold A; exact le_add_of_nonneg_left (by positivity)
  refine ⟨A*C,mul_pos (by linarith) p, fun q n => ?_⟩
  have x := log_p_pos q
  refine ⟨exp (C^(n+d+1+1) * (d * log q.val)),one_le_exp (by positivity),?_,?_⟩
  · intro j le
    change exp (_ * (j * log q.val)) ≤ _
    gcongr
  · rw [← exp_nat_mul,exp_le_exp,mul_pow]
    rw [show n+d+1+1=d+1+(n+1) by omega,pow_add]
    calc
      _ = (d*C^(d+1)*d)*C^(n+1)*log q.val := by ring
      _ ≤ _ := by
        gcongr
        exact le_trans (le_add_of_nonneg_right zero_le_one)
          (le_self_pow₀ this (by omega))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit
