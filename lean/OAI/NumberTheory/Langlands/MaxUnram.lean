module

public import OAI.NumberTheory.Langlands.LocalFieldUnram
import OAI.NumberTheory.Langlands.InertiaIndex
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.ClosureHom.OfIntermediate

/-!
# Value group of maximal unramified extension
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open IntermediateField

section

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

lemma exists_norm_eq_unram (h : ramIndex K L = 1) (x : L) : ∃ y : K, ‖x‖ = ‖y‖ := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  refine ⟨(uniformizer K : K) ^ ordInt x,?_⟩
  rw [norm_zpow,norm_uniformizer_eq K L,h,pow_one]
  exact (isUnif_uniformizer L).norm_eq_zpow hx

end

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable {K} (L : IntermediateField K (AlgClosure K)) [FiniteDimensional K L]

lemma le_maxUnram_iff : L ≤ maxUnram K ↔ ramIndex K L = 1 := by
  rw [maxUnram, le_iff_le, ← ClosureHom.ofIntermediate_range, ClosureHom.inertia_le_range]
  exact (isometry_algebraMap K L).continuous

lemma eq_unram (h : ramIndex K L = 1) :
    letI : NeZero (resDegree K L) := ⟨(resDegree_pos K L).ne'⟩
    L = unram K (resDegree K L) := by
  have : NeZero (resDegree K L) := ⟨(resDegree_pos K L).ne'⟩
  refine (eq_of_le_of_finrank_le ((unram_le_iff ..).mpr dvd_rfl) ?_).symm
  rw [finrank_unram, ← ramIndex_mul_resDegree, h, one_mul]

lemma exists_norm_eq_maxUnram {x : AlgClosure K} (hx : x ∈ maxUnram K) :
    ∃ y : K, ‖x‖ = ‖y‖ := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
  exact exists_norm_eq_unram K K⟮x⟯ ((le_maxUnram_iff _).mp (adjoin_simple_le_iff.mpr hx))
    ⟨x,mem_adjoin_simple_self K x⟩

lemma norm_le_maxUnram {x : AlgClosure K} (hx : x ∈ maxUnram K) (hx' : ‖x‖ < 1) :
    ‖x‖ ≤ ‖(uniformizer K : K)‖ := by
  obtain ⟨y,he⟩ := exists_norm_eq_maxUnram hx
  rw [he, ← ord_pos] at hx'
  rw [he, ← ord_le_ord, ord_uniformizer]
  generalize ord K y = d at *
  cases d with
  | top => exact le_top
  | coe n =>
    change (↑(1:ℤ) : WithTop ℤ) ≤ ↑n
    have : 0 < n := WithTop.coe_lt_coe.mp hx'
    exact WithTop.coe_le_coe.mpr (by omega)

end OAI.NumberTheory.Langlands
