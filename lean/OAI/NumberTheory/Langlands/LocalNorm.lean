module

public import OAI.Analysis.Langlands.NormedFieldIsometries
public import OAI.NumberTheory.Langlands.RingHom.RingNorm
import OAI.NumberTheory.Langlands.AbsDegree
import OAI.NumberTheory.Langlands.ArchClosure
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic

/-!
# Norm and trace in local extensions
-/

public section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]
  {L : Type} [NontriviallyNormedField L] [LocalFld L]

section Algebra

variable [Algebra K L] [NormSMulClass K L]

theorem norm_algebra_norm (x : L) :
    ‖Algebra.norm K x‖ = ‖x‖ ^ Module.finrank K L := by
  have := LocalFld.finiteDimensional K L
  have h (σ : L →ₐ[K] AlgClosure K) : ‖σ x‖ = ‖x‖ :=
    (isometry_of_isAlgebraic σ).norm_map_of_map_zero (map_zero _) x
  rw [← norm_algebraMap'' (L := AlgClosure K), Algebra.norm_eq_prod_embeddings, norm_prod]
  simp [h]

theorem modulus_norm (x : L) :
    modulus K (Algebra.norm K x) = modulus L x := by
  apply NNReal.eq
  rw [coe_modulus, coe_modulus, norm_algebra_norm, ← pow_mul, mul_comm,
    absDegree_mul_finrank]

variable (L)

theorem continuous_algebra_norm : Continuous (Algebra.norm K (S := L)) := by
  have := LocalFld.finiteDimensional K L
  apply (isometry_algebraMap K (AlgClosure K)).isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, Algebra.norm_eq_prod_embeddings]
  exact continuous_finsetProd _ (fun σ _ => (isometry_of_isAlgebraic σ).continuous)

theorem continuous_trace : Continuous (Algebra.trace K L) := by
  have := LocalFld.finiteDimensional K L
  apply (isometry_algebraMap K (AlgClosure K)).isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, trace_eq_sum_embeddings]
  exact continuous_finsetSum _ (fun σ _ => (isometry_of_isAlgebraic σ).continuous)

variable {L}

theorem norm_trace_le [IsUltrametricDist K] (x : L) :
    ‖Algebra.trace K L x‖ ≤ ‖x‖ := by
  have := LocalFld.finiteDimensional K L
  rw [← norm_algebraMap'' (L := AlgClosure K), trace_eq_sum_embeddings]
  exact Finset.sum_induction _ (fun y => ‖y‖ ≤ ‖x‖)
    (fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb))
    (by simp)
    (fun σ _ => ((isometry_of_isAlgebraic σ).norm_map_of_map_zero (map_zero _) x).le)

end Algebra
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.RingHom
open scoped _root_.RingHom

open Analysis.Langlands Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {L : Type} [NontriviallyNormedField L] [LocalFld L]
  {f : K →+* L}

theorem continuous_algebraNorm (hf : Isometry f) : Continuous f.algebraNorm :=
  letI := normedAlgebraOfIsometry f hf
  continuous_algebra_norm K L

theorem continuous_algebraTrace (hf : Isometry f) : Continuous f.algebraTrace :=
  letI := normedAlgebraOfIsometry f hf
  continuous_trace K L

theorem modulus_algebraNorm (hf : Isometry f) (x : L) :
    modulus K (f.algebraNorm x) = modulus L x :=
  letI := normedAlgebraOfIsometry f hf
  modulus_norm K x

theorem norm_algebraTrace_le [IsUltrametricDist K] (hf : Isometry f) (x : L) :
    ‖f.algebraTrace x‖ ≤ ‖x‖ :=
  letI := normedAlgebraOfIsometry f hf
  norm_trace_le K x

end OAI.NumberTheory.Langlands.RingHom
