module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.PhaseCost
public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Digits
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws

/-!
# Digit tick
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

namespace MatrixAction

open DigitPhase ComplexGL

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

variable {n : ℕ}

/-- At the Fourier tick the cost is exactly shear displacement. -/
theorem bill_tick {x : A (Bits n)} (hx : Lower 0 x) :
    T.bill x 1 (digitPhase n (tick n)) = displacement id x (A.anchor _ 1) := by
  let g (a : Bits n) := perm (Equiv.addRight a)
  obtain ⟨U,hU,e⟩ := digitPhase_tick n
  rw [funext e]
  rw [T.bill_const_conj x 1 (fun a => (g a).kronecker (1 : ComplexGL (Fin 2))) hU,
    T.bill_left _ _ _ g]
  refine (T.bill_mask x id zero_le_one (hx (fun a => (Equiv.subRight a).symm))).trans ?_
  rw [displacement, ← dist_run (shear id)]
  have h (w : A (Bits n × Bits n)) :
        run (shear id) (run (shear id).symm w) = w := run_inv' _ _
  rw [h, dist_comm]

private theorem defect_lip [StateSpace.Facts] [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    defect f x y ≤ √(width Y) * displacement f x y := by
  have h := (lipschitz_entropy Prod.snd).dist_le_mul (run (shear f) (x ⊠ y)) (x ⊠ y)
  have e : entropy (x ⊠ y) Prod.snd = - A.length y :=
    (entropy_pack_right x y id).trans (entropy_id _)
  simp only [Real.dist_eq, entropy_run, e, shannon_snd, sub_neg_eq_add] at h
  exact (le_abs_self _).trans h

theorem tick_length [StateSpace.Facts] {x : A (Bits n)} (hx : Lower 0 x)
    {b : ℝ} (hb : T.bill x 1 (digitPhase n (tick n)) ≤ b) :
    width (Bits n) ≤ A.length x + √(width (Bits n)) * b := by
  rw [T.bill_tick hx] at hb
  let y := A.anchor (Bits n) 1
  have h : D y x ≤ √(width (Bits n)) * b :=
    (defect_lip id x y).trans (by gcongr)
  have hn : 0 ≤ D x y := defect_nonneg ..
  have hy : A.length y = width (Bits n) := by simp [y]
  linarith [D_sub y x]

include T in
/-- The digitPhase can use a fixed frequency list. -/
theorem digitPhase_eq (z : ℂ) :
    digitPhase n z = ticket k (fun a => (a.frac : ℂ)) (fun a =>
      ((2^n : ℂ)^2 / k * z) * (a.frac : ℂ)) := by
  funext a
  simp only [digitPhase, ticket]
  congr 1
  funext i
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one T.one_le_k).ne'
  simp only [digitPulse, pairFreq, Bits.frac]
  split <;> push_cast <;> field_simp

theorem digitPhase_price (x : A (Bits n)) (z : ℂ) :
    T.bill x 1 (digitPhase n z) ≤
      T.pay x (((2^n : ℂ)^2 / k * z) • fun a => (a.frac : ℂ)) := by
  rw [T.digitPhase_eq]
  exact T.fee_le_pay x _ fun i => by
    rw [Complex.norm_real, Real.norm_of_nonneg i.frac_nonneg]
    exact i.frac_lt_one.le

/-- Direct detection when the digit is short enough. -/
theorem direct_length [StateSpace.Facts] (h : 8 * (2 : ℝ)^n ≤ k)
    {x : A (Bits n)} (hx : Lower 0 x) :
    width (Bits n) ≤ A.length x + √(width (Bits n)) * T.pay x (fun a => (a.frac : ℂ)) := by
  refine T.tick_length hx ((T.digitPhase_price ..).trans (T.pay_unit x _ ?_))
  have hk : 0 < k := zero_lt_one.trans_le T.one_le_k
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le,
    norm_pow, norm_pow, Complex.norm_ofNat]
  calc
    _ ≤ _ * (8 / 2^n) := mul_le_mul_of_nonneg_left (norm_tick n) (by positivity)
    _ ≤ 1 := by field_simp; linarith

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel
