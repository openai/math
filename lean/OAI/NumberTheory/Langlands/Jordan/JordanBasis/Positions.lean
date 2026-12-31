module

public import OAI.NumberTheory.Langlands.Jordan.Count

/-! `count` computed on *any* Jordan basis. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan.JordanBasis

open Module Function

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
  {A : End k V} {a : ι → k} {m : ι → ℕ} (B : JordanBasis A a m) (x : k)

private theorem shift_last (i) : (A - x • (1 : End k V)) (B.basis ⟨i, Fin.last _⟩) =
    (a i - x) • B.basis ⟨i, Fin.last _⟩ := by simp [B.last, sub_smul]

private theorem shift_cast (i) (j : Fin (m i)) :
    (A - x • (1 : End k V)) (B.basis ⟨i, j.castSucc⟩) =
      (a i - x) • B.basis ⟨i, j.castSucc⟩ + B.basis ⟨i, j.succ⟩ := by
  simp [B.step, sub_smul]
  abel

private theorem step_iff (n : ℕ) (S : Submodule k V) (i : ι) :
    (∀ j : Fin (m i + 1), (a i = x → n ≤ j) →
      (A - x • (1 : End k V)) (B.basis ⟨i, j⟩) ∈ S) ↔
    ∀ j : Fin (m i + 1), (a i = x → n+1 ≤ j) → B.basis ⟨i, j⟩ ∈ S := by
  by_cases h : a i = x
  · subst x
    simp only [forall_const]
    constructor
    · intro H j
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        intro hj
        simpa only [shift_cast, sub_self, zero_smul, zero_add] using H j.castSucc (by simpa using hj)
    · intro H j
      cases j using Fin.lastCases with
      | last => rw [shift_last]; simp
      | cast j =>
        intro hj
        simpa only [shift_cast, sub_self, zero_smul, zero_add] using H j.succ (by simpa using hj)
  · simp only [h, false_implies, true_implies]
    constructor
    · intro H j
      induction j using Fin.reverseInduction with
      | last =>
        exact (S.smul_mem_iff (sub_ne_zero.mpr h)).mp (shift_last B x i ▸ H _)
      | cast j ih =>
        apply (S.smul_mem_iff (sub_ne_zero.mpr h)).mp
        rw [eq_sub_iff_add_eq.mpr (shift_cast B x i j).symm]
        exact S.sub_mem (H _) ih
    · intro H j
      cases j using Fin.lastCases with
      | last => rw [shift_last]; exact S.smul_mem _ (H _)
      | cast j => rw [shift_cast]; exact S.add_mem (S.smul_mem _ (H _)) (H _)

theorem range_eq (n : ℕ) :
    LinearMap.range ((A - x • (1 : End k V)) ^ n) =
      Submodule.span k (B.basis '' {p | a p.1 = x → n ≤ p.2.val}) := by
  induction n with
  | zero =>
    simp [B.basis.span_eq]
    exact LinearMap.range_id
  | succ n ih =>
    rw [pow_succ', End.mul_eq_comp, LinearMap.range_comp, ih]
    apply eq_of_forall_ge_iff
    intro S
    rw [Submodule.map_le_iff_le_comap]
    simp only [Submodule.span_le, Set.image_subset_iff]
    simp only [Set.subset_def, Sigma.forall,
      Set.mem_ofPred, Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap]
    exact forall_congr' (step_iff B x n S)

variable [FiniteDimensional k V]
include B

theorem finite : Finite ι := by
  have := B.basis.linearIndependent.finite
  exact Finite.of_surjective (Sigma.fst : ((i : ι) × Fin (m i + 1)) → _) fun i => ⟨⟨i, 0⟩, rfl⟩

theorem nullity_sum [Fintype ι] [DecidableEq k] (n : ℕ) :
    nullity A x n = ∑ i, if a i = x then min (m i + 1) n else 0 := by
  have h := rank_add_nullity A x n
  let P : Set ((i : ι) × Fin (m i + 1)) := {p | a p.1 = x → n ≤ p.2.val}
  rw [B.range_eq, Set.image_eq_range, finrank_span_eq_card,
    finrank_eq_card_basis B.basis] at h
  swap
  · exact B.basis.linearIndependent.comp (Subtype.val : P → _) Subtype.val_injective
  have he : nullity A x n = Fintype.card {p : (i : ι) × Fin (m i + 1) // ¬ (a p.1 = x → n ≤ p.2.val)} := by
    rw [Fintype.card_subtype_compl, ← h]
    exact (Nat.add_sub_cancel_left _ _).symm
  rw [he, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a i = x
  swap
  · simp [h]
  simp only [h, true_implies, not_le, ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < n then 1 else 0), ← Finset.card_filter]
  rw [show {j ∈ Finset.range (m i + 1) | j < n} = Finset.range (min (m i + 1) n)
      by ext; simp, Finset.card_range]

theorem count_eq_card (r : ℕ) :
    count A x r = Nat.card {i // a i = x ∧ m i = r} := by
  classical
  have := B.finite
  let := Fintype.ofFinite ι
  rw [← add_left_inj (nullity A x r), ← add_left_inj (nullity A x (r+2)), count_add]
  rw [B.nullity_sum, B.nullity_sum, B.nullity_sum, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a i = x
  swap
  · simp [h]
  simp only [h, ↓reduceIte, true_and]
  split_ifs <;> omega

theorem semisimpleAt_iff :
    SemisimpleAt A x ↔ ∀ i, a i = x → m i = 0 := by
  classical
  have := B.finite
  let := Fintype.ofFinite ι
  constructor
  · intro h i hi
    by_contra hm
    have : Nonempty {j // a j = x ∧ m j = m i} := ⟨i, hi, rfl⟩
    have c : 0 < count A x (m i) := by rw [B.count_eq_card]; exact Nat.card_pos
    exact c.ne' (count_of_semisimpleAt A x h (Nat.pos_of_ne_zero hm))
  · intro h
    rw [semisimpleAt_iff_nullity, B.nullity_sum, B.nullity_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · rename_i hi
      simp [h i hi]
    · exact le_rfl

end OAI.NumberTheory.Langlands.Jordan.JordanBasis
