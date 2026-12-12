module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import OAI.NumberTheory.Transcendence.Shared.Grid.Mv

/-!
# Probe grids

Multivariate interpolation with cost exponential in the degree
over an arbitrary nontrivially normed field, via binary trees.

Adapts code from Shared.Grid.Vandermonde and Shared.Grid.Mv.

Part of MapConcentration (map concentration). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open scoped MvPolynomialNorm
open MvPolynomial

open Grid Finset

private def separated {E : Type} [NormedField E] {I : Type} [Fintype I] [DecidableEq I]
    (z : I → E) (i : I) :=
  ∏ j, if j = i then (1 : ℝ) else ‖z i - z j‖

variable {E : Type} [NontriviallyNormedField E]

/-- Binary tree with only exponential loss in distance products. -/
private theorem exists_binary_separated_set (t : E) (ht : ‖t‖ ≤ 1/8) (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (z : I → E),
      Fintype.card I = 2 ^ k ∧ (∀ i, ‖z i‖ ≤ 1/4) ∧
      ∀ i, (‖t‖/2 * ‖t‖) ^ Fintype.card I ≤ separated z i := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => 0, by simp,
      fun i => by rw [norm_zero]; norm_num, fun i => ?_⟩
    simp [separated]
    nlinarith [norm_nonneg t]
  | succ k ih =>
    obtain ⟨I, iI, dI, z, hz, hnorm, hsep⟩ := ih
    let b : Bool → E := fun s => if s then 1 else 0
    let w : Bool × I → E := fun p => t * (b p.1 + z p.2)
    refine ⟨_, inferInstance, inferInstance, w, by simp [hz, pow_succ', Fintype.card_prod],
      ?_, ?_⟩
    · rintro ⟨s, i⟩
      change ‖t * (b s + z i)‖ ≤ _
      rw [norm_mul]
      have hb : ‖b s‖ ≤ 1 := by cases s <;> simp [b]
      apply le_trans (mul_le_mul ht ((norm_add_le ..).trans (add_le_add hb (hnorm i)))
        (norm_nonneg _) (by norm_num))
      norm_num
    rintro ⟨s, i⟩
    rw [Fintype.card_prod, Fintype.card_bool, two_mul, pow_add]
    apply le_trans (mul_le_mul_of_nonneg_left (hsep i) (by positivity))
    unfold separated
    rw [← card_univ, ← prod_const, ← prod_mul_distrib, Fintype.prod_prod_type_right]
    refine prod_le_prod₀ (fun _ _ => by split <;> positivity) fun j _ => ?_
    have expand (f : Bool → ℝ) : ∏ a, f a = f (!s) * f s := by
      rw [Fintype.prod_bool]
      cases s <;> simp [mul_comm]
    rw [expand, mul_assoc, ite_eq_right (show ((!s), j) ≠ (s, i) by simp)]
    apply mul_le_mul
    · change ‖t‖ / 2 ≤ ‖t * (b s + z i) - t * (b (!s) + z j)‖
      rw [← mul_sub, norm_mul, div_eq_mul_one_div,
        show b s + z i - (b (!s) + z j) = b s - b (!s) - (z j - z i) by abel]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply le_trans _ (norm_sub_norm_le ..)
      rw [show ‖b s - b (!s)‖ = 1 by cases s <;> simp [b]]
      linarith [hnorm i, hnorm j, norm_sub_le (z j) (z i)]
    · simp only [Prod.mk.injEq, true_and]
      split
      · linarith
      · simp [w, ← mul_sub]
    · split <;> positivity
    · positivity

private theorem basisTree (E : Type) [NontriviallyNormedField E] :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ d : ℕ, 0 < d →
      ∃ (I : Type) (_ : Fintype I) (z : I → E),
        d < Fintype.card I ∧ Fintype.card I ≤ 2 * d ∧ (∀ i, ‖z i‖ ≤ 1/2) ∧
        Function.Injective z ∧ ∀ i j, ‖lagrange (Fintype.card I) z j i‖ ≤ M ^ d := by
  obtain ⟨t, ht, ht'⟩ := NormedField.exists_norm_lt E (show (0 : ℝ) < 1/8 by norm_num)
  let q := ‖t‖/2 * ‖t‖
  let b := q⁻¹ * 2
  have hq : 0 < q := by unfold q; positivity
  have hb : 1 ≤ b := by
    unfold b
    rw [← div_eq_inv_mul, le_div_iff₀ hq]
    unfold q
    nlinarith
  refine ⟨b ^ 2, one_le_pow₀ hb, fun d hd => ?_⟩
  obtain ⟨I, iI, dI, z, hc, hz, hs⟩ := exists_binary_separated_set t ht'.le (Nat.log 2 d + 1)
  have hD : d < Fintype.card I := hc ▸ Nat.lt_pow_succ_log_self (by decide) d
  have hn : Fintype.card I ≤ 2 * d := by
    rw [hc, pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ hd.ne')
  refine ⟨I, iI, z, hD, hn, fun i => (hz i).trans (by norm_num), ?_, ?_⟩
  · intro i j e
    by_contra h
    refine (lt_of_lt_of_le (pow_pos hq _) (hs i)).ne' ?_
    exact prod_eq_zero (mem_univ j) (by rw [ite_eq_right (Ne.symm h), e, sub_self, norm_zero])
  intro i j
  rw [← pow_mul]
  apply le_trans _ (pow_le_pow_right₀ hb hn)
  have hsub : ∀ x y : E, ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    intro x y
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (abv_lagrange (v := NormedField.toAbsoluteValue E) hsub z j i).trans ?_
  change ∏ k ∈ univ.erase i, (‖z i - z k‖⁻¹ * 2 * max 1 ‖z k‖) ≤ _
  have hm (k) : max 1 ‖z k‖ = 1 := max_eq_left ((hz k).trans (by norm_num))
  simp only [hm, mul_one]
  unfold b
  rw [prod_mul_distrib, prod_const, prod_inv_distrib, mul_pow, inv_pow]
  apply mul_le_mul (inv_anti₀ (pow_pos hq _) ?_)
    (pow_le_pow_right₀ (by norm_num) (card_erase_le.trans card_univ.le))
    (by positivity) (by positivity)
  apply le_trans (hs i)
  unfold separated
  rw [← prod_erase_mul _ _ (mem_univ i), ite_eq_left rfl, mul_one]
  exact le_of_eq (prod_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1)

private theorem sum_bound {J F : Type} [Fintype J] [SeminormedAddCommGroup F]
    {f : J → F} {b c : ℝ} (hb : 0 ≤ b) (hc : (Fintype.card J : ℝ) ≤ c)
    (hf : ∀ j, ‖f j‖ ≤ b) :
    ‖∑ j, f j‖ ≤ c * b := by
  refine (norm_sum_le_of_le _ (fun j _ => hf j)).trans ?_
  simpa using mul_le_mul_of_nonneg_right hc hb

/-- A finite set of probes on the half unit disk seeing the coefficient norm
up to exponential loss. -/
public theorem probes (ι E : Type) [Fintype ι] [NontriviallyNormedField E] :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ d : ℕ, 0 < d →
      ∃ (J : Type) (_ : Fintype J) (u : J → ι → E),
        (Fintype.card J : ℝ) ≤ M ^ d ∧ (∀ j i, ‖u j i‖ ≤ 1/2) ∧
        ∀ P : MvPolynomial ι E, P.totalDegree ≤ d →
          ∀ b : ℝ, 0 ≤ b → (∀ j, ‖eval (u j) P‖ ≤ b) → ‖P‖ ≤ M ^ d * b := by
  classical
  obtain ⟨M, hM, H⟩ := basisTree E
  let s : ℝ := 4 ^ Fintype.card ι
  let t : ℝ := M ^ Fintype.card ι
  have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
  have ht : 1 ≤ t := one_le_pow₀ hM
  have hst : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le hs ht
  have hss : s ≤ s * (s * t) := le_mul_of_one_le_right (by positivity) hst
  refine ⟨_, hs.trans hss, fun d hd => ?_⟩
  obtain ⟨I, iI, z, hdI, hI, hz, hzi, hL⟩ := H d hd
  have h4 : (Fintype.card I : ℝ) ≤ 4 ^ d := by
    have : Fintype.card I ≤ 4 ^ d := calc
      _ ≤ 2 * d := hI
      _ ≤ 2 ^ d * 2 ^ d :=
        Nat.mul_le_mul (le_self_pow₀ (by decide) hd.ne') Nat.lt_two_pow_self.le
      _ = _ := (mul_pow 2 2 d).symm
    exact_mod_cast this
  have hc : (Fintype.card (ι → I) : ℝ) ≤ s ^ d := by
    unfold s
    rw [Fintype.card_fun, Nat.cast_pow, pow_right_comm]
    exact pow_le_pow_left₀ (by positivity) h4 _
  refine ⟨ι → I, inferInstance, fun j i => z (j i),
    hc.trans (pow_le_pow_left₀ (by positivity) hss _), fun j i => hz _, ?_⟩
  intro P hP b hb hval
  rw [← mvL_interp (fun _ => hzi)
    (fun i => ((degreeOf_le_totalDegree P i).trans hP).trans_lt hdI)]
  rw [mul_pow, mul_assoc]
  apply sum_bound (by positivity) hc
  intro j
  rw [mul_comm _ b]
  refine (norm_mul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hb)
  · rw [norm_C]; exact hval j
  rw [mvL, mul_pow]
  have hc' : (Fintype.card (ι → Fin (Fintype.card I)) : ℝ) ≤ s ^ d := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hc
  apply sum_bound (by positivity) hc'
  intro e
  unfold t
  rw [norm_monomial, norm_prod, pow_right_comm,
    ← card_univ (α := ι), ← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hL ..

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
