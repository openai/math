module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde
import Mathlib.Data.Finset.Sort

/-!
# Discrete Remez estimates

Normalized unit scale; a regularly spaced subfamily of density ≥ 1/R controls
a degree ≤ d polynomial with loss C(d) R^d. We need > d samples. Coefficients
and small-argument behavior controlled too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Polynomial

/-- Real function given by a univariate polynomial of degree ≤ d. -/
def UniDeg (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ d ∧ f = fun t => p.eval t

variable {ι : Type*} {f g : ℝ → ℝ} {d e : ℕ}

theorem UniDeg.mono (hf : UniDeg d f) (h : d ≤ e) : UniDeg e f := by
  obtain ⟨p, hp, rfl⟩ := hf
  exact ⟨p, hp.trans h, rfl⟩

theorem UniDeg.const (c : ℝ) : UniDeg d (fun _ => c) :=
  ⟨C c, by simp, by simp⟩

theorem UniDeg.var : UniDeg 1 (fun t => t) :=
  ⟨X, by simp, by simp⟩

theorem UniDeg.add (hf : UniDeg d f) (hg : UniDeg d g) :
    UniDeg d (fun t => f t + g t) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, by simp⟩

theorem UniDeg.neg (hf : UniDeg d f) : UniDeg d (fun t => -f t) := by
  obtain ⟨p, hp, rfl⟩ := hf
  exact ⟨-p, by simpa using hp, by simp⟩

theorem UniDeg.sub (hf : UniDeg d f) (hg : UniDeg d g) :
    UniDeg d (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem UniDeg.mul (hf : UniDeg d f) (hg : UniDeg e g) :
    UniDeg (d + e) (fun t => f t * g t) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq), by simp⟩

theorem UniDeg.mul_const (hf : UniDeg d f) (c : ℝ) :
    UniDeg d (fun t => f t * c) :=
  hf.mul (e := 0) (.const c)

theorem UniDeg.const_mul (hf : UniDeg d f) (c : ℝ) :
    UniDeg d (fun t => c * f t) :=
  ((UniDeg.const (d := 0) c).mul hf).mono (Nat.zero_add _).le

theorem UniDeg.sum {F : ℝ → ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, UniDeg d (fun t => F t i)) :
    UniDeg d (fun t => ∑ i ∈ s, F t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _
  | insert _ _ hi ih =>
    simp only [sum_insert hi]
    simp only [forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem UniDeg.prod {F : ℝ → ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, UniDeg d (fun t => F t i)) :
    UniDeg (d * #s) (fun t => ∏ i ∈ s, F t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _
  | insert _ _ hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi]
    simp only [forall_mem_insert] at h
    exact (h.1.mul (ih h.2)).mono (by rw [Nat.mul_succ, Nat.add_comm])

theorem UniDeg.pow (hf : UniDeg d f) (m : ℕ) :
    UniDeg (d * m) (fun t => f t ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact .const _
  | succ m ih => simp only [pow_succ, Nat.mul_succ]; exact ih.mul hf

theorem UniDeg.comp (hf : UniDeg d f) (hg : UniDeg e g) :
    UniDeg (d * e) (fun t => f (g t)) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p.comp q, natDegree_comp_le.trans (Nat.mul_le_mul hp hq), by simp⟩

theorem UniDeg.comp_affine (hf : UniDeg d f) (hg : UniDeg 1 g) :
    UniDeg d (fun t => f (g t)) :=
  (hf.comp hg).mono (Nat.mul_one _).le

/-- A set of more than d samples with effective density ≥ 1/R. -/
structure Samples (d : ℕ) (R : ℝ) (A : Finset ι) (z : ι → ℝ) : Prop where
  one_le : 1 ≤ R
  card : d < #A
  unit : ∀ i ∈ A, |z i| ≤ 1
  sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ |z i - z j| * (R * #A)

variable {A : Finset ι} {z : ι → ℝ} {R S : ℝ}

theorem Samples.nonempty (h : Samples d R A z) : A.Nonempty :=
  card_pos.mp ((Nat.zero_le d).trans_lt h.card)

theorem Samples.nonneg (h : Samples d R A z) (hf : ∀ i ∈ A, |f (z i)| ≤ S) : 0 ≤ S := by
  obtain ⟨i, hi⟩ := h.nonempty
  exact (abs_nonneg _).trans (hf i hi)

private theorem accumulated {n : ℕ} {w : Fin n → ℝ} {L : ℝ}
    (h : ∀ i j, i < j → 1 ≤ (w j - w i) * L) :
    ∀ i j, i ≤ j → (j.val : ℝ) - i.val ≤ (w j - w i) * L := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    have hm : Monotone fun i => w i * L - i.val := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith only [h i.castSucc i.succ Fin.castSucc_lt_succ]
    exact fun i j hij => by linarith only [hm hij]

private theorem spaced {n : ℕ} {w : Fin n → ℝ} (hd : d < n)
    (h : ∀ i j, i < j → 1 ≤ (w j - w i) * (R * n)) :
    ∃ σ : Fin (d+1) → Fin n, ∀ i j, i < j →
      1 ≤ (w (σ j) - w (σ i)) * (R * (d+1) * 2) := by
  let k := n / (d+1)
  have hk : 0 < k := Nat.div_pos hd (Nat.succ_pos _)
  let σ (i : Fin (d+1)) : Fin n := ⟨k * i, by
    exact (Nat.mul_lt_mul_of_pos_left i.isLt hk).trans_le (Nat.div_mul_le_self ..)⟩
  have hn : n ≤ k * ((d+1) * 2) := calc
    n ≤ k * (d+1) + (d+1) := (Nat.lt_div_mul_add (Nat.succ_pos _)).le
    _ ≤ k * (d+1) + k * (d+1) := by gcongr; exact Nat.le_mul_of_pos_left _ hk
    _ = _ := by rw [← mul_two, Nat.mul_assoc]
  refine ⟨σ, fun i j hij => ?_⟩
  have hkj : (σ i).val + k ≤ (σ j).val := by
    change k * i + k ≤ k * j
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hij
  have hn0 : 0 < n := (Nat.zero_le d).trans_lt hd
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n by positivity)
  calc
    _ ≤ (k : ℝ) * ((d+1)*2) := by rw [one_mul]; exact_mod_cast hn
    _ ≤ ((w (σ j) - w (σ i)) * (R*n)) * ((d+1)*2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine le_trans ?_ (accumulated h (σ i) (σ j) (by omega))
      rw [le_sub_iff_add_le']
      exact_mod_cast hkj
    _ = _ := by ring

/-- Extract d+1 well-spaced samples at resolution comparable to 1/(d R). -/
theorem Samples.spaced_nodes (h : Samples d R A z) :
    ∃ i : Fin (d+1) → ι, (∀ a, i a ∈ A) ∧
      ∀ a b, a ≠ b → 1 ≤ |z (i a) - z (i b)| * (R * (d+1) * 2) := by
  have hc : #(A.image z) = #A := by
    apply card_image_of_injOn
    intro i hi j hj he
    by_contra hij
    exact not_le.mpr zero_lt_one (by simpa [he] using h.sep i hi j hj hij : (1 : ℝ) ≤ 0)
  let w := (A.image z).orderEmbOfFin hc
  have hw (a) : ∃ i ∈ A, z i = w a := mem_image.mp (orderEmbOfFin_mem _ hc a)
  choose i hi hii using hw
  have hs (a b) (hab : a < b) : 1 ≤ (w b - w a) * (R * #A) := by
    have hlt : z (i a) < z (i b) := by rw [hii, hii]; exact w.strictMono hab
    rw [← hii, ← hii, ← abs_of_pos (sub_pos.mpr hlt)]
    exact h.sep _ (hi b) _ (hi a) (fun he => hlt.ne' (congrArg z he))
  obtain ⟨σ, hσ⟩ := spaced h.card hs
  have hR := h.one_le
  refine ⟨fun a => i (σ a), fun a => hi _, fun a b hab => ?_⟩
  rw [hii, hii]
  rcases hab.lt_or_gt with hab | hba
  · rw [abs_sub_comm]
    exact (hσ a b hab).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  · exact (hσ b a hba).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

/-- Degree-only factor in our discrete Remez estimates. -/
def remezCost (d : ℕ) : ℝ :=
  (d+1) * ((d+1) * (4 * (d+1)) ^ d)

theorem one_le_remezCost (d : ℕ) : 1 ≤ remezCost d := by
  have hd : (1 : ℝ) ≤ d+1 := le_add_of_nonneg_left (Nat.cast_nonneg d)
  exact one_le_mul_of_one_le_of_one_le hd
    (one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ (by linarith)))

theorem Samples.coeff_le (h : Samples d R A z) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hS : ∀ i ∈ A, |p.eval (z i)| ≤ S) (k : ℕ) :
    |p.coeff k| ≤ (d+1) * (4 * (d+1)) ^ d * R ^ d * S := by
  obtain ⟨i, hi, hsep⟩ := h.spaced_nodes
  let w := fun a => z (i a)
  have hw : Function.Injective w := by
    intro a b he
    by_contra hab
    change z (i a) = z (i b) at he
    have := hsep a b hab
    norm_num [he] at this
  have hp' : p.degree < Fintype.card (Fin (d+1)) := by
    rw [Fintype.card_fin]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  let j := Fin.last k
  have he := congrFun (lagrange_mulVec_eval hw hp') j
  change ∑ a, lagrange _ w j a * p.eval (w a) = p.coeff k at he
  rw [← he]
  have hsub (x y : ℝ) : |x - y| ≤ 2 * max |x| |y| := by
    rw [two_mul]
    exact (abs_sub x y).trans (add_le_add (le_max_left ..) (le_max_right ..))
  have hR := h.one_le
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _
    ((4 * (d+1) * R) ^ d * S) ?_).trans ?_)
  · intro a _
    rw [abs_mul]
    refine mul_le_mul ?_ (hS _ (hi a)) (abs_nonneg _) (by positivity)
    have hlag := abv_lagrange (v := AbsoluteValue.abs) hsub w j a
    simp only [AbsoluteValue.abs_apply] at hlag
    have heq : (4 * (d+1) * R) ^ d = ∏ _b ∈ univ.erase a, 4 * (d+1) * R := by
      simp [card_erase_of_mem]
    rw [heq]
    refine hlag.trans (prod_le_prod₀ (by intros; positivity) (fun b hb => ?_))
    have hab := (mem_erase.mp hb).1.symm
    rw [max_eq_left (show |w b| ≤ 1 from h.unit _ (hi b)), mul_one]
    have hpos : 0 < |w a - w b| := abs_pos.mpr (sub_ne_zero.mpr (hw.ne hab))
    have hinv : |w a - w b|⁻¹ ≤ R * (d+1) * 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos, mul_comm]
      exact hsep a b hab
    exact (mul_le_mul_of_nonneg_right hinv (by norm_num)).trans_eq (by ring)
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_pow]
    exact le_of_eq (by simp only [mul_assoc])

private theorem Samples.linear_le (h : Samples d R A z) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hS : ∀ i ∈ A, |p.eval (z i)| ≤ S)
    (w : ℕ → ℝ) (B : ℝ) (hw : ∀ j ≤ d, |w j| ≤ B) :
    |∑ j ∈ range (d+1), p.coeff j * w j| ≤ remezCost d * R ^ d * S * B := by
  have hR := h.one_le
  have hS0 := h.nonneg (f := fun t => p.eval t) hS
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _
    ((d+1) * (4 * (d+1)) ^ d * R ^ d * S * B) ?_).trans ?_)
  · intro j hj
    rw [abs_mul]
    exact mul_le_mul (h.coeff_le hp hS j) (hw j (Nat.le_of_lt_succ (mem_range.mp hj)))
      (abs_nonneg _) (by positivity)
  · exact le_of_eq (by simp only [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      remezCost, mul_assoc])

/-- Discrete Remez, with possible extrapolation to any t. -/
theorem Samples.eval_le (h : Samples d R A z) (hf : UniDeg d f)
    (hS : ∀ i ∈ A, |f (z i)| ≤ S) (t : ℝ) :
    |f t| ≤ remezCost d * R ^ d * S * max 1 |t| ^ d := by
  obtain ⟨p, hp, rfl⟩ := hf
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  apply h.linear_le hp hS (fun j => t ^ j)
  intro j hj
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 _) j).trans
    (pow_le_pow_right₀ (le_max_left ..) hj)

theorem Samples.eval_unit_le (h : Samples d R A z) (hf : UniDeg d f)
    (hS : ∀ i ∈ A, |f (z i)| ≤ S) {t : ℝ} (ht : |t| ≤ 1) :
    |f t| ≤ remezCost d * R ^ d * S := by
  simpa only [max_eq_left ht, one_pow, mul_one] using h.eval_le hf hS t

theorem Samples.sub_zero_le (h : Samples d R A z) (hf : UniDeg d f)
    (hS : ∀ i ∈ A, |f (z i)| ≤ S) {t : ℝ} (ht : |t| ≤ 1) :
    |f t - f 0| ≤ remezCost d * R ^ d * S * |t| := by
  obtain ⟨p, hp, rfl⟩ := hf
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply h.linear_le hp hS (fun j => t ^ j - 0 ^ j)
  intro j _
  cases j with
  | zero => simp
  | succ j =>
    rw [zero_pow (Nat.succ_ne_zero _), sub_zero, abs_pow, pow_succ]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

theorem Samples.deriv_zero_le (h : Samples d R A z) (hf : UniDeg d f)
    (hS : ∀ i ∈ A, |f (z i)| ≤ S) :
    |deriv f 0| ≤ remezCost d * R ^ d * S := by
  have hR := h.one_le
  have hS0 := h.nonneg hS
  obtain ⟨p, hp, rfl⟩ := hf
  rw [Polynomial.deriv, ← coeff_zero_eq_eval_zero, coeff_derivative, Nat.cast_zero, zero_add,
    zero_add, mul_one]
  refine (h.coeff_le hp hS 1).trans ?_
  unfold remezCost
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by simp)) (by positivity)) hS0

theorem shifted_grid_unit {n a i : ℕ} (hi : i ∈ Ico a (a+n)) :
    |((i : ℝ) - a) / n| ≤ 1 := by
  obtain ⟨hil, hir⟩ := mem_Ico.mp hi
  have hil' : (a : ℝ) ≤ i := by exact_mod_cast hil
  have hir' : (i : ℝ) < a + n := by exact_mod_cast hir
  have hn : (0 : ℝ) < n := by linarith
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hil') hn.le), div_le_one hn]
  linarith

theorem Samples.shifted_grid {n a : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Ico a (a+n)) (hd : d < #A) (hR : 1 ≤ R) (hr : n ≤ R * #A) :
    Samples d R A (fun i => ((i : ℝ) - a) / n) := by
  refine ⟨hR, hd, fun i hi => shifted_grid_unit (hA hi), fun i hi j _ hij => ?_⟩
  have hn : 0 < n := by have := mem_Ico.mp (hA hi); omega
  have hn' : (0 : ℝ) < n := by positivity
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hn']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [div_mul_cancel₀ _ hn'.ne']
  rcases hij.lt_or_gt with hij | hji
  · rw [abs_sub_comm]
    exact (le_abs_self _).trans' (by rw [le_sub_iff_add_le']; exact_mod_cast hij)
  · exact (le_abs_self _).trans' (by rw [le_sub_iff_add_le']; exact_mod_cast hji)

theorem Samples.grid {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ range n) (hd : d < #A) (hR : 1 ≤ R) (hr : n ≤ R * #A) :
    Samples d R A (fun i => (i : ℝ) / n) := by
  have h : A ⊆ Ico 0 (0+n) := by simpa only [zero_add, range_eq_Ico] using hA
  simpa only [Nat.cast_zero, sub_zero] using shifted_grid h hd hR hr

theorem Samples.range {n : ℕ} (hn : d < n) :
    Samples d 1 (range n) (fun i => (i : ℝ) / n) :=
  grid Subset.rfl (by simpa using hn) le_rfl (by simp)

end OAI.NumberTheory.Transcendence.Grid
