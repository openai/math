module

public import OAI.NumberTheory.Langlands.ArtinLower
public import OAI.NumberTheory.Langlands.Ram.Integral
import OAI.NumberTheory.Langlands.Param.FiniteAverage

open MeasureTheory Set
open scoped Classical

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LowerArtin

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L] [IsGalois K L]
  (Q : Param Gal(L/K))

omit [IsGalois K L] in
lemma density (r : ℝ) :
    (∑ᶠ g, (Ram.contactDensity g r : ℂ) * (Q.char 1 - Q.char g)) =
      Q.dim - (Q.fixedDim (Ram.upper K L r) : ℂ) := by
  have := LocalFld.finiteDimensional K L
  let S := Ram.upper K L r
  have e := Q.char_fixed_image (MonoidHom.id _) Q.char (fun _ ↦ rfl) S S (by simp) 1
  simp [finsum_eq_sum_of_fintype] at e
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype (· ∈ S)]
  have h (g : {g // g ∉ S}) : g.val ∉ S := g.property
  simp [Ram.contactDensity, show Ram.upper K L r = S from rfl,
    ← Finset.mul_sum, Finset.sum_sub_distrib, e,h]
  field_simp

public lemma lowerSum_contact :
    (lowerSum Q : ℂ) = ∑ᶠ g, Ram.contactR g * (Q.char 1 - Q.char g) := by
  have := LocalFld.finiteDimensional K L
  rw [← integral_codim, ← integral_complex_ofReal]
  push_cast
  simp_rw [← density, finsum_eq_sum_of_fintype]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [integral_mul_const, integral_complex_ofReal]
    by_cases hg : g = 1
    · simp [hg]
    · rw [Ram.integral_contactDensity hg]
  · intro g _
    by_cases hg : g = 1
    · simp [hg]
    · exact ((Ram.integrableOn_contactDensity hg).ofReal).mul_const _

end OAI.NumberTheory.Langlands.LowerArtin
