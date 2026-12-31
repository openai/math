module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Setup
import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Spectrum
import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Pair.Beam
import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Multiplier

/-!
# Dimension-dependent return estimate
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ComplexConjugate InnerProductSpace Real

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn


private lemma chords_aux (h : ℤ) (l : Circle) (m : Multiset Circle) :
    (m.map fun w : Circle => ‖(w : ℂ) ^ h - (l : ℂ)‖ ^ 2).sum =
      2 * (m.card - (conj (l : ℂ) * (m.map fun w : Circle => (w : ℂ) ^ h).sum).re) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons w m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, mul_add, Complex.add_re]
    rw [ih, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_zpow,
      Circle.norm_coe, Circle.norm_coe, one_zpow, mul_comm ((w : ℂ) ^ h)]
    ring

private lemma include_duplicates [DecidableEq Circle] (m : Multiset Circle)
    (f : Circle → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ∑ w ∈ m.toFinset, f w ≤ (m.map f).sum := by
  change (m.dedup.map f).sum ≤ _
  obtain ⟨a, ha⟩ := exists_add_of_le (Multiset.dedup_le m)
  conv_rhs => rw [ha, Multiset.map_add, Multiset.sum_add]
  apply le_add_of_nonneg_right
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
  exact hf w

private lemma chords [DecidableEq Circle] (h : ℤ) (l : Circle) (m : Multiset Circle) :
    ∑ w ∈ m.toFinset, ‖(w : ℂ) ^ h - (l : ℂ)‖ ^ 2 ≤
      2 * m.card * (1 - (conj (l : ℂ) * trace m h).re) := by
  refine (include_duplicates _ _ (fun _ => sq_nonneg _)).trans ?_
  have ht : (m.map fun w : Circle => (w : ℂ) ^ h).sum = trace m h * m.card := by
    by_cases hm : m.card = 0
    · simp [Multiset.card_eq_zero.mp hm]
    exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm)).symm
  rw [chords_aux, ht, ← mul_assoc, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im]
  apply le_of_eq
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma cauchy (s : Finset Circle) (A : Circle → V)
    (H : Flat s A 2) (b : Circle → ℂ) :
    ‖∑ w ∈ s, b w • A w‖ ^ 2 ≤ 2 * ∑ w ∈ s, ‖b w‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_smul]
  refine (s.sum_mul_sq_le_sq_mul_sq (fun w => ‖b w‖) (fun w => ‖A w‖)).trans ?_
  rw [H.energy, mul_comm]

namespace Score

variable {m : Multiset Circle} {Z : ℤ → V}

theorem trace_bound (H : Score m Z) (j h : ℤ) (l : Circle) :
    ‖Z (j + h) - (l : ℂ) • Z j‖ ^ 2 ≤
      4 * m.card * (1 - (conj (l : ℂ) * trace m h).re) := by
  classical
  obtain ⟨A, hA⟩ := H.expand j
  have hF : Flat m.toFinset A 2 := fun n => by rw [← hA, H.norm_sq]
  have hj : Z j = ∑ w ∈ m.toFinset, A w := by simpa using hA 0
  rw [hA, hj, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  refine (cauchy _ _ hF (fun w => (w : ℂ) ^ h - (l : ℂ))).trans ?_
  linear_combination 2 * (chords h l m)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {U U' M : W} {x x' : ℂ →ₗ[ℝ] W}

/-- Return estimate (first part): flag and score control by the normalized trace. -/
theorem return_trace (H : Score m Z) (j h : ℤ)
    (P : Pair (Z j) (Z (j + h)) U U' M x x') (l : Circle) :
    ‖U' - U‖ ^ 2 ≤ ‖Z (j + h) - (l : ℂ) • Z j‖ ^ 2 ∧
    ‖Z (j + h) - (l : ℂ) • Z j‖ ^ 2 ≤
      4 * m.card * (1 - (conj (l : ℂ) * trace m h).re) :=
  ⟨P.flag_le (H.norm_sq _) (H.norm_sq _) _, H.trace_bound ..⟩

/-- Choosing the phase. -/
theorem return_abs (H : Score m Z) (j h : ℤ)
    (P : Pair (Z j) (Z (j + h)) U U' M x x') :
    ‖U' - U‖ ^ 2 ≤ 4 * m.card * (1 - ‖trace m h‖) := by
  let l := Circle.exp (trace m h).arg
  have ht : (conj (l : ℂ) * trace m h).re = ‖trace m h‖ := by
    have ht' : (‖trace m h‖ : ℂ) * (l : ℂ) = trace m h := Complex.norm_mul_exp_arg_mul_I _
    rw [mul_comm]
    conv_lhs => rw [← ht']
    rw [← Circle.coe_inv_eq_conj, mul_assoc, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one, mul_one, Complex.ofReal_re]
  rw [← ht]
  obtain ⟨h₁, h₂⟩ := H.return_trace j h P l
  exact h₁.trans h₂

end Score

end OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn
