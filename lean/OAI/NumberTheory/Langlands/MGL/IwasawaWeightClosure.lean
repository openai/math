module

public import OAI.NumberTheory.Langlands.IwasawaWeight
import OAI.NumberTheory.Langlands.LocalIwasawaIntegral
import OAI.NumberTheory.Langlands.MGL.UnipQLemmas
import OAI.NumberTheory.Langlands.HaarBasic
import OAI.Topology.Langlands.SubgroupSecondCountable

/-!
# Integrability of the Iwasawa weight on N\G
-/

public section

namespace OAI.NumberTheory.Langlands.MGL

open _root_.MeasureTheory

theorem iwasawaWeightIntegrable : IwasawaWeightIntegrable where
  integrable_iwasawaWeight {K} _ _ _ _ {n ε} hε := by
    let dk : Measure (maxK n K) := Measure.haar
    let da : Measure (Fin n → Kˣ) := Measure.haar
    obtain ⟨c, p⟩ := exists_borel_uak (unipHaar n (stdCharacter K).haar) da dk (localHaar n K)
    have eq : QEquivariant (unip n K).subtype (iwasawaWeight ε) :=
      qEquivariant_iff.mpr (iwasawaWeight_unip ε)
    rw [(p.equiv_quot (isQHaar_unipLocalQ n K)
      (continuous_iwasawaWeight ε).stronglyMeasurable eq).integrable_iff]
    refine (((integrable_diagWeight_rpow da hε).comp_snd dk).const_mul c).congr ?_
    filter_upwards with z
    have h := iwasawaWeight_apply ε 1 z.2 z.1
    rw [Subgroup.coe_one, one_mul] at h
    rw [h, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ (borelDelta_pos _).ne']

end OAI.NumberTheory.Langlands.MGL
