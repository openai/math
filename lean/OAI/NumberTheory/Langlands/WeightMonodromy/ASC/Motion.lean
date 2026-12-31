module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Wiring
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Recipe.Fidget
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Economy
import OAI.NumberTheory.Langlands.FinLaw.EntropyPi
import OAI.NumberTheory.Langlands.FinLaw.Stability

/-!
# Small phase shifts

If the phase shift in each coordinate is small relative to
the noise length, bound the associated movement via the fidget
bound. The error entropy there is at most that of the vector of
carries when adding these small shifts within noise digits.
Each carry can be bounded on its own by entropy subadditivity.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity Real

private theorem bin_ternary_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    binEntropy x + x * log 3 ≤ 4 * √x := by
  have h (y : ℝ) (hy : 0 ≤ y) : y * log y⁻¹ ≤ 1 - y := by
    rcases hy.eq_or_lt with h|h
    · rw [← h]; simp
    · calc
        _ ≤ y * (y⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hy
        _ = _ := by field_simp
  have hs : x * log x⁻¹ ≤ 2 * √x - 2 * x := by
    have he : log x⁻¹ = (2 : ℝ) * log (√x)⁻¹ := by
      rw [log_inv, log_inv, log_sqrt hx]; ring
    rw [he, ← sq_sqrt hx]
    rw [sqrt_sq (sqrt_nonneg _)]
    linear_combination 2 * √x * h (√x) (sqrt_nonneg _)

  have hxroot : x ≤ √x := by
    apply le_sqrt hx hx |>.2
    nlinarith
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog_eq_neg]
  rw [log_inv] at hs
  have hb := h (1-x) (by linarith)
  rw [log_inv] at hb
  linear_combination hs + hb
    + x * log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
    + hxroot + sqrt_nonneg x

/-- If the cost of every nonzero symbol can be paid from a small
amount plus an increase in potential under a permutation, the entropy
is small. -/
private theorem ternary_entropy {Ω : Type} [Finite Ω] [Nonempty Ω]
    (E : Ω → Option Bool) (φ : Ω ≃ Ω) (f : Ω → ℝ)
    (r η : ℝ) (hr : 0 < r)
    (h : ∀ x, (if E x ≠ none then (1 : ℝ) else 0) * r ≤
      η * r + (f x - f (φ x))) :
    (FinLaw.unif Ω).entropy E ≤ 4 * √η := by
  have hb : (FinLaw.unif Ω).prob {x | E x ≠ none} ≤ η := by
    apply (mul_le_mul_iff_left₀ hr).mp
    rw [FinLaw.prob_eq_expect, ← FinLaw.expect_mul_const]
    apply (FinLaw.expect_mono _ (fun x _ => h x)).trans
    rw [FinLaw.expect_add, FinLaw.expect_sub, ← FinLaw.expect_map _ φ f,
      FinLaw.map_unif_equiv, FinLaw.expect_const, sub_self, add_zero]
  apply (FinLaw.entropy_le_err _ E none).trans
  have : Nat.card (Option Bool) = 3 := by simp [Nat.card_eq_fintype_card]
  rw [this, Nat.cast_ofNat]
  apply (bin_ternary_le (FinLaw.prob_nonneg ..) (FinLaw.prob_le_one ..)).trans
  gcongr

private def liftDigit (L : ℕ) : Option Bool → ℤ
  | none => 0
  | some false => -(L : ℤ)
  | some true => L

/-- The carry is ternary; its sign agrees with the sign of the
increment. -/
private theorem encode {L : ℕ} {e : ℤ} (he : |e| ≤ L)
    (x y : Fin L) (h : (L : ℤ) ∣ (x.val : ℤ) + e - y.val) :
    ∃ b, (x.val : ℤ) + e - y.val = liftDigit L b ∧
      (if b ≠ none then (L : ℤ) else 0) ≤
        |e| + ((if 0 ≤ e then (x.val : ℤ) else -(x.val : ℤ))
          - (if 0 ≤ e then (y.val : ℤ) else -(y.val : ℤ))) := by
  obtain ⟨k,hk⟩ := h
  have hp := le_abs_self e
  have hm := neg_le_abs e
  have hk₁ : -2 < k := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left h' (show (0 : ℤ) ≤ L by omega)
    omega
  have hk₂ : k < 2 := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left h' (show (0 : ℤ) ≤ L by omega)
    omega

  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl|rfl|rfl
  · refine ⟨some false, ?_⟩
    simp [liftDigit]
    split <;> omega
  · refine ⟨none, ?_⟩
    simp [liftDigit]
    split <;> omega
  · refine ⟨some true, ?_⟩
    simp [liftDigit]
    split <;> omega

private theorem carry_entropy {Ω : Type} [Finite Ω] [Nonempty Ω]
    {L : ℕ} [NeZero L] (Q : ℕ) (φ : Ω ≃ Ω) (r : Ω → ℤ) (n : Ω → Fin L)
    {η : ℝ} (hη : η ≤ 1) (hr : ∀ x, |(r x : ℝ)| ≤ η * L) (hk : ∀ x, r (φ x) = r x)
    (hd : ∀ x, (L : ℤ) ∣ ((n x).val : ℤ) + r x - (n (φ x)).val) :
    (FinLaw.unif Ω).entropy
      (fun x => ((n x).val : ZMod Q) + (r x : ZMod Q) - ((n (φ x)).val : ZMod Q)) ≤
      4 * √η := by
  have hr' (x) : |r x| ≤ (L : ℤ) := by
    have h := (hr x).trans (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg L))
    rw [one_mul] at h
    exact_mod_cast h
  choose b hb hcost using (fun x => encode (hr' x) _ _ (hd x))
  have he (x) := congrArg (fun z : ℤ => (z : ZMod Q)) (hb x)
  push_cast at he
  simp_rw [he]
  apply (FinLaw.entropy_comp_le _ b (fun d => (liftDigit L d : ZMod Q))).trans

  let f (x : Ω) : ℝ := if 0 ≤ r x then (n x).val else -((n x).val : ℝ)
  apply ternary_entropy b φ f L η (Nat.cast_pos.mpr (NeZero.pos _))
  intro x
  apply le_trans _ (add_le_add_left (hr x) _)
  dsimp only [f]
  rw [hk, ite_mul, one_mul, zero_mul]
  exact_mod_cast hcost x

private theorem dvd_shift {L : ℕ} [NeZero L] (n : Fin L) (r : ℤ) :
    (L : ℤ) ∣ (n.val : ℤ) + r - (n + (ZMod.finEquiv L).symm r).val := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← finEquiv_apply, ← finEquiv_apply (n + _), map_add, RingEquiv.apply_symm_apply,
    sub_self]

namespace Recipe

variable [EN.PredictionResults]
  {S : Static} {G I : Type} (R : Recipe G I) (i : I) {A : Alphabet}

theorem movement_bound {C : Climate S} (hc : C.Valid)
    (e : A → R.Phase i) (ht : 0 ≤ R.theta) {η : ℝ} (hη : η ≤ 1)
    (he : ∀ a j, ∃ r : ℤ, e a j = (r : ZMod R.Q) ∧ |(r : ℝ)| ≤ η * R.L i) :
    R.movement C i e ^ 2 ≤ 64 * R.theta^2 * R.d i * √η := by
  choose r hr hs using he
  let δ (a : A) : R.Noise i := fun j => (ZMod.finEquiv _).symm (r a j)
  let φ := (R.fidget i A δ).symm.toEquiv
  let n (j : Fin (R.d i)) (x : A.prod (R.Cell i)) := x.2.2 j
  let carry (j : Fin (R.d i)) (x : A.prod (R.Cell i)) : ZMod R.Q :=
    ((n j x).val : ZMod R.Q) + e x.1 j - (n j (φ x)).val

  let p := FinLaw.unif (A.prod (R.Cell i))
  have h (j) : p.entropy (carry j) ≤ 4 * √η := by
    simp only [carry, hr]
    exact carry_entropy R.Q φ (fun x => r x.1 j) (n j) hη (fun x => hs x.1 j)
      (fun x => rfl) (fun x => dvd_shift (n j x) (r x.1 j))
  calc
    _ ≤ 16 * R.theta^2 * p.entropy (fun x j => carry j x) :=
      R.fidget_bound i A hc δ e ht
    _ ≤ 16 * R.theta^2 * ∑ _ : Fin (R.d i), (4 * √η) := by
      gcongr
      exact (p.entropy_joint_le carry).trans (Finset.sum_le_sum (fun j _ => h j))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end Recipe
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
