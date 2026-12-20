module

public import OAI.NumberTheory.ShaFiniteness.Pad.Det

/-!
# Discriminant and local different
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real
open Module


private lemma discr_matrix (F : Type) [Field F] [NumberField F] (p : Nat.Primes)
    [DecidableEq (FinEmb F p)] :
    ∃ b : Basis (FinEmb F p) ℤ (𝓞 F),
      (discr F : Cp p) = (Matrix.of fun i j : FinEmb F p => i (b j)).det ^ 2 := by
  let f : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ FinEmb F p :=
    Fintype.equivOfCardEq (((Embeddings.card F (Cp p)).trans
      (finrank_eq_card_basis (integralBasis F))).symm)
  refine ⟨(RingOfIntegers.basis F).reindex f, ?_⟩
  rw [← map_intCast (algebraMap ℚ (Cp p)), coe_discr, ← Algebra.discr_reindex _ _ f,
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two _ _ _ (RingHom.equivRatAlgHom _ _),
    ← Matrix.det_transpose]
  congr 2
  ext i j
  change i (integralBasis F (f.symm j)) = i _
  rw [integralBasis_apply, Basis.reindex_apply]


lemma discr_sum (K : Amb) [NumberField K] (p : Nat.Primes) :
    -log ‖(discr K : Cp p)‖ = ∑ v : FinEmb K p, localDiffAt v := by
  let := LinearOrder.lift' _ (Fintype.equivFin (FinEmb K p)).injective
  obtain ⟨b,hb⟩ := discr_matrix K p
  let M := Matrix.of fun i j : FinEmb K p => table p (b j) i
  have hi : (discr K : Cp p) = (algebraMap (cpInt p) (Cp p)) M.det ^ 2 := by
    rw [hb, RingHom.map_det]
    rfl
  rw [hi, norm_pow]
  refine det_contacts M (le_antisymm (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr fun j => table_mem _)) (Submodule.span_le.mpr ?_))
  rintro _ ⟨x,rfl⟩
  rw [← b.sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_zsmul]
  apply Submodule.smul_of_tower_mem
  exact Submodule.subset_span ⟨i,rfl⟩


open scoped BigOperators

lemma diffLog_avg (K : Amb) [NumberField K] (p : Nat.Primes) :
    diffLog K p = 𝔼 v : FinEmb K p, localDiffAt v := by
  rw [Fintype.expect_eq_sum_div_card, Embeddings.card, diffLog, discr_sum]

lemma unram_iff :
    Unram K p ↔ ∀ e : Pad p, localDiff K e = 0 := by
  have hp : 0 < ‖(discr K : Cp p)‖ := norm_pos_iff.mpr
    (Int.cast_ne_zero.mpr (discr_ne_zero _))
  have nn (v : FinEmb K p) : 0 ≤ localDiffAt v := by
    obtain ⟨e,rfl⟩ := padRes_surjective K p v; exact diff_nonneg K e
  rw [Unram, ← cp_norm_int_unit, ← exp_log hp, exp_eq_one_iff, ← neg_eq_zero, discr_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun v _ => nn v)]
  refine ⟨fun h e => h _ (Finset.mem_univ _), fun h v _ => ?_⟩
  obtain ⟨e,rfl⟩ := padRes_surjective K p v
  exact h e

end OAI.NumberTheory.ShaFiniteness.Ram
