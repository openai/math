module

public import OAI.NumberTheory.Langlands.Tensor.Format.Legs
public import Mathlib.Analysis.Complex.Basic

/-!
# Sign decompositions balancing contractions

Ingredient of the arithmetic step in the height proof (P1; here
with an unblocked modular comparison). We shall split a local
contraction of the input rows, using bounded integer digits. They
are chosen not to amplify certain Frobenius errors by too much,
even though the contraction could have exponentially large operator
norm.

Suppose we have a vector for each row. Given a choice of local
signs (0 or ±1 on each key at each site), we may sum these vectors
with the corresponding products of signs. Call the choice balanced
if the squared ℓ² norm of this sum is ≤ total squared mass in the
vectors.

We decompose the constant 1 on rows into an integer combination of
*balanced* sign choices (as functions given by products). Up to
logarithmic cost per site, these can thus replace summation over
rows. One-site argument: start with ±1 vector signs balanced, flip
globally so ≤ half negative, recurse on the negatives.
-/

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Finset
open scoped Classical
noncomputable section

variable {κ ι : Type} [Fintype ι]

private def energy (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

private theorem energy_zero : energy (0 : ι → ℂ) = 0 := by simp [energy]

private theorem energy_neg (v : ι → ℂ) : energy (-v) = energy v := by simp [energy]

private theorem energy_nn (v : ι → ℂ) : 0 ≤ energy v :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem parallelogram (x y : ι → ℂ) :
    energy (x + y) + energy (-x + y) = 2 * (energy x + energy y) := by
  unfold energy
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.neg_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
  ring

private theorem signs_on (v : κ → ι → ℂ) (s : Finset κ) :
    ∃ f : κ → ℤ, (∀ a, |f a| = 1) ∧
      energy (∑ a ∈ s, f a • v a) ≤ ∑ a ∈ s, energy (v a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp [energy_zero]⟩
  | @insert a s ha ih =>
    obtain ⟨f,hf,h⟩ := ih
    let y := ∑ a ∈ s, f a • v a
    obtain ⟨e,he,hc⟩ : ∃ e : ℤ, |e| = 1 ∧ energy (e • v a + y) ≤ energy (v a) + energy y := by
      by_cases h' : energy (v a + y) ≤ energy (v a) + energy y
      · exact ⟨1, by simp, by simpa⟩
      · refine ⟨-1, by simp, ?_⟩
        rw [neg_smul, one_smul]
        linarith [parallelogram (v a) y]
    refine ⟨fun b => if b = a then e else f b, fun b => ?_, ?_⟩
    · dsimp only
      split <;> simp [he, hf]
    · dsimp only
      rw [sum_insert ha, sum_insert ha, ite_eq_left rfl]
      have hy : (∑ b ∈ s, (if b = a then e else f b) • v b) = y :=
        sum_congr rfl fun b hb => by rw [ite_eq_right (ne_of_mem_of_not_mem hb ha)]
      rw [hy]
      exact hc.trans (add_le_add (le_refl _) h)

private theorem signs_half (v : κ → ι → ℂ) (s : Finset κ) :
    ∃ f : κ → ℤ, (∀ a, |f a| = 1) ∧
      energy (∑ a ∈ s, f a • v a) ≤ ∑ a ∈ s, energy (v a) ∧
      2 * #{a ∈ s | f a = -1} ≤ #s := by
  obtain ⟨f,hf,h⟩ := signs_on v s
  by_cases hm : 2 * #{a ∈ s | f a = -1} ≤ #s
  · exact ⟨f,hf,h,hm⟩
  refine ⟨-f, by simp [hf], ?_, ?_⟩
  · simpa only [Pi.neg_apply, neg_smul, sum_neg_distrib, energy_neg]
  · have he : {a ∈ s | (-f) a = -1} = s \ {a ∈ s | f a = -1} := by
      ext a
      simp only [mem_filter, Pi.neg_apply, mem_sdiff]
      rcases (abs_eq (show (0 : ℤ) ≤ 1 by decide)).mp (hf a) with e|e <;>
        by_cases ha : a ∈ s <;> norm_num [ha,e]
    rw [he]
    have hc := card_sdiff_add_card_eq_card (filter_subset (fun a => f a = -1) s)
    omega

variable [Fintype κ]

private theorem signs_decomp (v : κ → ι → ℂ) (d : ℕ) (s : Finset κ) (hs : #s < 2 ^ d) :
    ∃ f : Fin d → κ → ℤ, (∀ i a, |f i a| ≤ 1) ∧
      (∀ i, energy (∑ a, f i a • v a) ≤ ∑ a, energy (v a)) ∧
      (∀ a, ∑ i : Fin d, 2 ^ i.val * f i a = if a ∈ s then 1 else 0) := by
  induction d generalizing s with
  | zero =>
    simp at hs
    exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [hs]⟩
  | succ d ih =>
    obtain ⟨f,hf,h,hm⟩ := signs_half v s
    obtain ⟨g,hg,hge,hgs⟩ := ih {a ∈ s | f a = -1} (by rw [pow_succ] at hs; omega)
    refine ⟨Fin.cons (fun a => if a ∈ s then f a else 0) g, ?_, ?_, ?_⟩
    · intro i a
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        split <;> simp [hf]
      | succ i => simpa using hg i a
    · intro i
      cases i using Fin.cases with
      | zero =>
        have he : ∑ a, (if a ∈ s then f a else 0) • v a = ∑ a ∈ s, f a • v a := by
          simp [ite_smul]
        simp only [Fin.cons_zero, he]
        exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => energy_nn _)
      | succ i => simpa using hge i
    · intro a
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
        pow_zero, one_mul, pow_succ', mul_assoc, ← mul_sum, hgs, mem_filter]
      rcases (abs_eq (show (0 : ℤ) ≤ 1 by decide)).mp (hf a) with e|e <;>
        by_cases ha : a ∈ s <;> norm_num [ha,e]

variable {X α : Type} [Fintype α]

private theorem energy_disjoint (v : α → ι → ℂ)
    (h : ∀ i a b, v a i ≠ 0 → v b i ≠ 0 → a = b) :
    energy (∑ a, v a) = ∑ a, energy (v a) := by
  unfold energy
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_apply]
  by_cases hne : ∃ a, v a i ≠ 0
  · obtain ⟨a,ha⟩ := hne
    have hz : ∀ b, b ≠ a → v b i = 0 := fun b hb => by_contra fun e => hb (h i b a e ha)
    rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ => hz b),
        sum_eq_single_of_mem a (mem_univ _) (fun b _ hb => by simp [hz b hb])]
  · push Not at hne; simp [hne]

private theorem decompose_partial (A : Format X α) (d : ℕ) (hd : Fintype.card α < 2 ^ d)
    (v : α → ι → ℂ) (s : Finset X)
    (h : ∀ i a b, v a i ≠ 0 → v b i ≠ 0 → (∀ x ∈ s, A.eqAt x a b) → a = b) :
    ∃ (σ : Type) (_ : Fintype σ) (c : σ → ℤ) (f : σ → ∀ x, A.Key x → ℤ),
      Fintype.card σ = d ^ #s ∧
      (∀ j x k, |f j x k| ≤ 1) ∧
      (∀ j, energy (∑ a, (∏ x ∈ s, f j x (A.key x a)) • v a) ≤ ∑ a, energy (v a)) ∧
      (∀ a, ∑ j, c j * ∏ x ∈ s, f j x (A.key x a) = 1) := by
  induction s using Finset.induction_on generalizing ι with
  | empty =>
    have e := energy_disjoint v fun i a b ha hb => h i a b ha hb (by simp)
    exact ⟨Unit, inferInstance, 1, 1, by simp [e]⟩
  | @insert x s hx ih =>
    let := Fintype.ofFinite (A.Key x)
    let w (a) : A.Key x × ι → ℂ := fun r => if r.1 = A.key x a then v a r.2 else 0
    have ew (a) : energy (w a) = energy (v a) := by
      simp only [energy, Fintype.sum_prod_type, w]
      rw [sum_eq_single_of_mem (A.key x a) (mem_univ _) (fun _ _ hk => by simp [hk])]
      simp
    obtain ⟨σ, _, c, f, card, hf, hfe, hfs⟩ := ih w (by
      rintro ⟨k,i⟩ a b ha hb he
      simp [w] at ha hb
      apply h i a b ha.2 hb.2
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact (A.key_eq ..).mp (ha.1.symm.trans hb.1)
      · exact he y hy)
    let u (j a) := ∏ y ∈ s, f j y (A.key y a)
    let z (j) (k) : ι → ℂ := fun i => (∑ a, u j a • w a) (k,i)
    choose g hg hge hgs using fun j => signs_decomp (z j) d univ
      ((card_univ.trans_le
        (Fintype.card_le_of_surjective _ (A.surjective_key x))).trans_lt hd)
    let f' (j : σ × Fin d) := Function.update (f j.1) x (g j.1 j.2)
    have prod (j i a) : ∏ y ∈ insert x s, f' (j,i) y (A.key y a) =
        g j i (A.key x a) * u j a := by
      rw [prod_insert hx]
      simp only [f', Function.update_self]
      congr 1
      apply prod_congr rfl
      intro y hy
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hy hx)]
    refine ⟨σ × Fin d, inferInstance, fun j => c j.1 * 2 ^ j.2.val, f',
      by simp [card,hx,pow_succ], ?_, ?_, ?_⟩
    · rintro ⟨j,i⟩ y k
      by_cases h : y = x
      · subst y; simpa [f'] using hg j i k
      · simpa [f', h] using hf j y k
    · rintro ⟨j,i⟩
      simp only [prod]
      have he : ∑ k, g j i k • z j k = ∑ a, (g j i (A.key x a) * u j a) • v a := by
        funext b
        simp only [Finset.sum_apply, Pi.smul_apply, z, w, smul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_eq_single_of_mem (A.key x a) (mem_univ _) (fun _ _ hb => by simp [hb])]
        rw [ite_eq_left rfl, mul_smul]
      rw [← he]
      apply (hge j i).trans
      specialize hfe j
      simp only [ew] at hfe
      apply le_trans _ hfe
      unfold energy
      rw [Fintype.sum_prod_type]
    · intro a
      rw [Fintype.sum_prod_type, ← hfs a]
      apply sum_congr rfl
      intro j _
      simp only [prod, mul_assoc, ← mul_sum]
      simp_rw [← mul_assoc (2 ^ _) _ (u j a)]
      rw [← sum_mul, hgs, ite_eq_left (mem_univ _), one_mul]

/-- Integer combination of balanced choices giving the constant 1. -/
public theorem balanced_signs [Fintype X] (A : Format X α)
    (d : ℕ) (hd : Fintype.card α < 2 ^ d)
    (v : α → ι → ℂ) :
    ∃ (σ : Type) (_ : Fintype σ) (c : σ → ℤ) (f : σ → ∀ x, A.Key x → ℤ),
      Fintype.card σ = d ^ Fintype.card X ∧
      (∀ j x k, |f j x k| ≤ 1) ∧
      (∀ j, ∑ i, ‖∑ a, (∏ x, f j x (A.key x a)) • v a i‖ ^ 2 ≤ ∑ a, ∑ i, ‖v a i‖ ^ 2) ∧
      (∀ a, ∑ j, c j * ∏ x, f j x (A.key x a) = 1) := by
  obtain ⟨σ, _, c, f, card, hf, he, hs⟩ := decompose_partial A d hd v univ
    fun _ _ _ _ _ h => A.sep fun x => h x (mem_univ _)
  refine ⟨σ, inferInstance, c, f, card, hf, fun j => ?_, hs⟩
  simpa only [energy, Finset.sum_apply, Pi.smul_apply] using he j

end
end OAI.NumberTheory.Langlands.Tensor.HeightProof
