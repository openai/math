module

public import OAI.NumberTheory.Langlands.RingHom.Continuous
public import OAI.NumberTheory.Langlands.RamificationIndices
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.AbsDegree

/-!
# Isomorphism invariance of local field data
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RingEquiv
open _root_.RingEquiv

open Analysis.Langlands Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable {L : Type} [NontriviallyNormedField L] [LocalFld L]
variable (e : K ≃+* L) (he : Continuous e)
include he

theorem isometry_of_continuous_local : Isometry e :=
  e.toRingHom.isometry_of_continuous_local he

theorem norm_eq_of_continuous_local (x : K) : ‖e x‖ = ‖x‖ := by
  simpa using (e.isometry_of_continuous_local he).dist_eq x 0

theorem continuous_symm_of_continuous_local : Continuous e.symm := by
  apply (e.isometry_of_continuous_local he).isEmbedding.continuous_iff.mpr
  simp [Function.comp_def, continuous_id']

private abbrev isoAlg : NormedAlgebra K L :=
  normedAlgebraOfIsometry e.toRingHom (e.isometry_of_continuous_local he)

private theorem iso_finrank : letI := isoAlg e he; Module.finrank K L = 1 := by
  let := isoAlg e he
  simpa using (LinearEquiv.ofBijective (Algebra.linearMap K L) e.bijective).finrank_eq.symm

theorem absDegree_eq_of_continuous_local : absDegree K = absDegree L := by
  let := isoAlg e he
  rw [← absDegree_mul_finrank K L, iso_finrank e he, mul_one]

theorem modulus_eq_of_continuous_local (x : K) : modulus L (e x) = modulus K x := by
  rw [← NNReal.coe_inj, coe_modulus, coe_modulus,
    e.norm_eq_of_continuous_local he, e.absDegree_eq_of_continuous_local he]

variable [IsUltrametricDist K] [IsUltrametricDist L]

private theorem iso_indices :
    letI := isoAlg e he; ramIndex K L = 1 ∧ resDegree K L = 1 := by
  let := isoAlg e he
  have := ramIndex_mul_resDegree K L
  rwa [iso_finrank e he, mul_eq_one] at this

theorem resCard_eq_of_continuous_local : resCard K = resCard L := by
  let := isoAlg e he
  rw [resCard_eq_pow K L, (iso_indices e he).2, pow_one]

theorem ord_eq_of_continuous_local (x : K) : ord L (e x) = ord K x := by
  let := isoAlg e he
  change ord L (algebraMap K L x) = _
  rw [ord_algebraMap, (iso_indices e he).1, one_smul]

theorem isUnif_iff_of_continuous_local {x : K} : IsUnif (e x) ↔ IsUnif x := by
  rw [IsUnif, IsUnif, e.ord_eq_of_continuous_local he]

end OAI.NumberTheory.Langlands.RingEquiv
