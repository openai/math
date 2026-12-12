module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.LayerRanks
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords

/-!
# The comparison of test measurements

A linear combination of the measurements must be nonpositive for a feasible
test system. Apply the lower or upper rank bound as appropriate to each term.
The leading terms cancel, and each active layer contributes a gain proportional
to the polynomial dimension. The errors are controlled when the truncation
order is a sufficiently large fixed multiple of the polynomial degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds

open PolyAction FilteredTestSystem

/-! ## Choosing the degrees -/

private lemma growth {n h L : ℕ} (d : ℕ) (hn : h ≤ n) (hL : 1 ≤ L) :
    (L * d) ^ h ≤ L ^ n * n.factorial * Fintype.card (Mon (Fin h) d) := by
  rw [mul_pow, mul_assoc, Mon.card, Fintype.card_fin]
  apply Nat.mul_le_mul (pow_le_pow_right₀ hL hn)
  calc
    d ^ h ≤ (d + 1) ^ h := Nat.pow_le_pow_left (Nat.le_succ _) h
    _ ≤ (d + 1).ascFactorial h := Nat.pow_succ_le_ascFactorial ..
    _ = _ := Nat.ascFactorial_eq_factorial_mul_choose d h
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.factorial_le hn)

/-- Choose the ratio R/d first, then d. -/
theorem ExistsSeparatedDegrees.holds : ExistsSeparatedDegrees := by
  intro η hη n
  obtain ⟨L, hL⟩ := exists_nat_gt (max 1 (13 / η))
  obtain ⟨hL₁, hL₂⟩ := max_lt_iff.mp hL
  rw [div_lt_iff₀ hη] at hL₂
  have hL : 1 < L := by exact_mod_cast hL₁
  let d := L ^ n * n.factorial
  have hd : 0 < d := Nat.mul_pos (Nat.pow_pos (by omega)) n.factorial_pos
  refine ⟨d, L * d, hd, ?_, ?_⟩
  · simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hL hd
  intro h _hh hn q
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsmall : (↑(L * d) : ℝ) ^ h ≤ (d : ℝ) * q := by
    unfold q
    exact_mod_cast growth d hn hL.le
  calc
    _ ≤ _ := add_le_add le_rfl hsmall
    _ = (q * d) * 13 := by ring
    _ < (q * d) * (L * η) :=
      mul_lt_mul_of_pos_left hL₂ (mul_pos hq (Nat.cast_pos.mpr hd))
    _ = _ := by rw [Nat.cast_mul L d]; ring

/-! ## Targets -/

/-- Signed comparison between measurements. -/
def Signed (a b : Test → ℝ) : Prop :=
  ∀ t, if t.lower then a t ≤ b t else b t ≤ a t

variable (r : FilteredTestSystem)

/-- Raw value given a weight on each wire and an overall bonus B. -/
def raw (w : r.Wire → ℝ) (B : ℝ) (t : Test) : ℝ :=
  ∑ j : r.Keys t, (B + w j.val)

/-- Layer k, jet order R − 1 − k. -/
def fee (Δ : ℕ → ℝ) (k : ℕ) (t : Test) : ℝ :=
  Δ k * r.bound true t (r.R - 1 - k) +
  (1 - Δ k) * r.bound false t (r.R - 1 - k)

/-- The target as a function of test. -/
def target (w : r.Wire → ℝ) (B : ℝ) (Δ : ℕ → ℝ) (t : Test) : ℝ :=
  2 * (raw r w B t - ∑ k ∈ Finset.range r.R, fee r Δ k t)

/-! ## The contrast -/

private def q : ℝ := Fintype.card r.shape.Pin

private lemma q_nn : 0 ≤ q r := Nat.cast_nonneg _

private def contrast : (Test → ℝ) →ₗ[ℝ] ℝ :=
  let p : Test → (Test → ℝ) →ₗ[ℝ] ℝ := fun t => LinearMap.proj t
  p .PI - p .I - q r •
    (p .Top + p .B + p .V + p .Pc + p .XTV -
      p .G - p .VB - p .VQ - p .PcTN - p .XTVout)

private lemma contrast_apply (m : Test → ℝ) :
    contrast r m = m .PI - m .I - q r *
      (m .Top + m .B + m .V + m .Pc + m .XTV -
        m .G - m .VB - m .VQ - m .PcTN - m .XTVout) := by
  simp [contrast]

private lemma contrast_mono {a b : Test → ℝ} (h : Signed a b) :
    contrast r a ≤ contrast r b := by
  rw [contrast_apply, contrast_apply]
  refine sub_le_sub (sub_le_sub (h .PI) (h .I)) (mul_le_mul_of_nonneg_left ?_ (q_nn r))
  refine sub_le_sub ?_ (h .XTVout)
  refine sub_le_sub ?_ (h .PcTN)
  refine sub_le_sub ?_ (h .VQ)
  refine sub_le_sub ?_ (h .VB)
  refine sub_le_sub ?_ (h .G)
  refine add_le_add ?_ (h .XTV)
  refine add_le_add ?_ (h .Pc)
  refine add_le_add ?_ (h .V)
  exact add_le_add (h .Top) (h .B)

private lemma contrast_feas {m : Test → ℝ} (h : r.Feasible m) :
    contrast r m ≤ 0 := by
  rw [contrast_apply]
  exact sub_nonpos.mpr h

/-! ## Contrast of raw values

All contributions cancel except polynomial wires and the debit of
one constant wire per dimension.
-/

private def hit (s : Shade) (z : ℝ) (t : Test) : ℝ := if t.picks s then z else 0

private def toll (s : Shade) (z : ℝ) : ℝ :=
  match s with
  | .Ph => z
  | .Pc => z - q r * z
  | _ => 0

private lemma contrast_hit (s : Shade) (z : ℝ) :
    contrast r (hit s z) = toll r s z := by
  rw [contrast_apply]
  cases s <;> simp +decide [hit, toll]

private lemma sum_toll (z : r.Wire → ℝ) :
    ∑ i, toll r (r.shade i) (z i) = (∑ j, z (r.pin j)) - q r * z (r.pin 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have ho i : toll r (r.shade (.inl i)) (z (.inl i)) = 0 := rfl
  have ht i : toll r (r.shade (.inr (.inl i))) (z (r.tag i)) = 0 := by
    cases i <;> rfl
  have hp i : toll r (r.shade (.inr (.inr i))) (z (r.pin i)) =
      z (r.pin i) - if i = 0 then q r * z (r.pin i) else 0 := by
    rw [r.shade_pin]
    split
    · rfl
    · rw [sub_zero]; rfl
  simp only [ho, ht, hp, Finset.sum_sub_distrib, Finset.sum_const_zero, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable (w : r.Wire → ℝ) (B : ℝ)

private lemma contrast_raw :
    contrast r (raw r w B) = (∑ j, w (r.pin j)) - q r * w (r.pin 0) := by
  have rebuild : raw r w B = ∑ i, hit (r.shade i) (B + w i) := by
    funext t
    rw [Finset.sum_apply]
    symm
    change (∑ i, if r.allowed t i then (B + w i) else 0) = _
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [rebuild, map_sum]
  simp_rw [contrast_hit]
  rw [sum_toll r (fun i => B + w i), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  unfold q
  ring

private lemma contrast_raw_lower (hw : ∀ i, 0 ≤ w i) (hpc : w (r.pin 0) ≤ 10 * r.d) :
    -(q r * (10 * r.d)) ≤ contrast r (raw r w B) := by
  rw [contrast_raw, ← zero_sub]
  exact sub_le_sub (Finset.sum_nonneg fun _ _ => hw _)
    (mul_le_mul_of_nonneg_left hpc (q_nn r))

/-! ## Contrast of a layer's fees -/

private def error (i : ℕ) : ℝ := Fintype.card (Mon (Fin (r.h - 1)) i)

private lemma contrast_bound (active : Bool) (i : ℕ) :
    contrast r (fun t => r.bound active t i) =
      r.pinCount (r.R - 1 - i) + q r * r.constCount (r.R - 1 - i) +
      (if active then 1 else 0 : ℝ) * (error r i - q r) := by
  rw [contrast_apply]
  simp only [bound, error]
  ring

variable (Δ : ℕ → ℝ)

private lemma contrast_fee {k : ℕ} (hk : k < r.R) :
    contrast r (fee r Δ k) =
      r.pinCount k + q r * r.constCount k +
      (Δ k * error r (r.R - 1 - k) - Δ k * q r) := by
  let i := r.R - 1 - k
  have hi : r.R - 1 - i = k := by unfold i; omega
  change contrast r (Δ k • (fun t => r.bound true t i)
        + (1 - Δ k) • (fun t => r.bound false t i)) = _
  rw [map_add, map_smul, map_smul, contrast_bound, contrast_bound, hi]
  simp only [Bool.false_eq_true, ite_true, ite_false, smul_eq_mul]
  ring

private lemma pin_upper (k : ℕ) : r.pinCount k ≤ q r * r.constCount k := by
  rw [constCount]
  split
  · rw [mul_one]
    exact Nat.cast_le.mpr (Fintype.card_subtype_le _)
  · rw [mul_zero]
    have : IsEmpty {j : r.shape.Pin // k < r.shape.grade (r.pin j)} := ⟨by
      rintro ⟨j, hj⟩
      rw [r.grade_pin] at hj
      omega⟩
    simp [pinCount]

private lemma error_upper {i : ℕ} (hi : i < r.R) :
    error r i ≤ (r.R : ℝ) ^ (r.h - 1) := by
  unfold error
  have := Mon.card_le (Fin (r.h - 1)) i
  rw [Fintype.card_fin] at this
  exact_mod_cast this.trans (Nat.pow_le_pow_left hi _)

private lemma sum_constCount :
    ∑ k ∈ Finset.range r.R, r.constCount k = (r.d : ℝ) := by
  have hcut : {k ∈ Finset.range r.R | k < r.d} = Finset.range r.d := by
    ext
    simp only [Finset.mem_filter, Finset.mem_range]
    have := r.hdR
    omega
  simp_rw [constCount]
  rw [← Finset.sum_filter, hcut]
  simp

variable {η : ℝ}

private lemma fees_upper (hh : 0 < r.h) (hΔ : ∀ k < r.R, η ≤ Δ k ∧ Δ k ≤ 1) :
    contrast r (∑ k ∈ Finset.range r.R, fee r Δ k) ≤
    q r * r.d + q r * r.d + ((r.R : ℝ) ^ r.h - r.R * (η * q r)) := by
  rw [map_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range r.R,
          (q r * r.constCount k + q r * r.constCount k +
            ((r.R : ℝ) ^ (r.h - 1) - η * q r)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        rw [contrast_fee r Δ hk]
        refine add_le_add (add_le_add (pin_upper ..) le_rfl)
          (sub_le_sub ?_ (mul_le_mul_of_nonneg_right (hΔ k hk).1 (q_nn r)))
        exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (hΔ k hk).2).trans
          (error_upper r (by omega))
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_constCount,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← pow_succ', Nat.sub_add_cancel hh]

/-- The numerical obstruction. -/
lemma not_feasible
    (hw : ∀ i, 0 ≤ w i) (hpc : w (r.pin 0) ≤ 10 * r.d)
    (hh : 0 < r.h) (hn : r.h ≤ r.n)
    (hΔ : ∀ k < r.R, η ≤ Δ k ∧ Δ k ≤ 1)
    (space : DegreesSeparated η r.n r.d r.R)
    {m : Test → ℝ} (meet : Signed (target r w B Δ) m) :
    ¬ r.Feasible m := by
  intro h
  apply not_lt_of_ge ((contrast_mono r meet).trans (contrast_feas r h))
  have : target r w B Δ = (2 : ℝ) • (raw r w B - ∑ k ∈ Finset.range r.R, fee r Δ k) := by
    funext t
    simp only [target, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
  rw [this, map_smul, map_sub, smul_eq_mul]
  apply mul_pos (by norm_num)
  apply lt_of_lt_of_le _ (sub_le_sub (contrast_raw_lower r w B hw hpc)
    (fees_upper r Δ hh hΔ))
  specialize space r.h hh hn
  change q r * 12 * r.d + _ < q r * η * r.R at space
  linear_combination space

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds
