module

public import Mathlib.Topology.Algebra.Group.Matrix

/-! # Non-commutation lemma

Over a noncompact topological field, any subgroup in GL (degree≥2) which
covers modulo compact contains non-commuting elements.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

open Matrix

variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
  [TopologicalSpace F] [IsTopologicalRing F] [NoncompactSpace F]

lemma exists_noncommute [Nontrivial n] (S B : Set (GL n F))
    (hB : IsCompact B)
    (h : ∀ g, ∃ a ∈ S, ∃ b ∈ B, g = a*b) :
    ∃ a ∈ S, ∃ b ∈ S, a*b ≠ b*a := by
  by_contra! hcomm
  let T {i j : n} (hij : i ≠ j) (c : F) : GL n F :=
    ⟨transvection i j c, transvection i j (-c),
      by rw [transvection_mul_transvection_same i j hij, add_neg_cancel, transvection_zero],
      by rw [transvection_mul_transvection_same i j hij, neg_add_cancel, transvection_zero]⟩
  have miss (M : Matrix n n F) (hM : ∀ a ∈ S, M*a.val=a.val*M) (i j : n) :
      ¬ Function.Surjective (fun g : GL n F => ((g⁻¹).val * M * g.val) i j) := by
    let f (g : GL n F) := ((g⁻¹).val * M * g.val) i j
    have hf : Continuous f := by unfold f; fun_prop
    intro surj
    have all : f '' B = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨g,rfl⟩ := surj y
      obtain ⟨a,ha,b,hb,rfl⟩ := h g
      refine ⟨b,hb,?_⟩
      beta_reduce
      rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← mul_assoc, mul_assoc _ M, hM _ ha,
        ← mul_assoc _ _ M, mul_assoc _ _ a.val, Units.inv_mul, mul_one]
    exact NoncompactSpace.noncompact_univ (all ▸ hB.image hf)
  have diag (a) (ha : a ∈ S) : a.val = diagonal a.val.diag := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    rw [diagonal_apply_ne _ hij]
    by_contra hn
    apply miss a.val (fun b hb => congrArg Units.val (hcomm a ha b hb)) i i
    intro y
    let c : F := (y - a.val i i) / a.val i j
    refine ⟨T (Ne.symm hij) c, ?_⟩
    change (transvection j i (-c) * a.val * transvection j i c) i i = y
    rw [mul_assoc, transvection_mul_apply_of_ne _ _ _ _ hij, mul_transvection_apply_same]
    exact (congrArg (a.val i i + ·) (div_mul_cancel₀ _ hn)).trans (add_sub_cancel _ _)
  obtain ⟨i,j,hij⟩ := exists_pair_ne n
  let M := diagonal (fun k => if i = k then (1:F) else 0)
  refine miss M (fun a ha => ?_) i j ?_
  · rw [diag a ha]; exact (commute_diagonal ..).eq
  · intro y
    refine ⟨T hij y, ?_⟩
    change (transvection i j (-y) * M * transvection i j y) i j = y
    rw [mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same]
    simp [M,hij,hij.symm]


end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
