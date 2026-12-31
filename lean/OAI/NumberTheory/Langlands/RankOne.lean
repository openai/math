module

public import OAI.NumberTheory.Langlands.UCusp.Operations
public import OAI.NumberTheory.Langlands.CompactOne
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.Decompose

/-!
# Rank-one cusp representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

variable (F : Type) [Field F] [NumberField F]

local notation "G" => MGL 1 (Adele F)

instance : IsFiniteMeasure (autoMeasure 1 F) := by
  constructor
  rw [← spaceMeasure_univ]
  exact isCompact_univ.measure_lt_top

namespace UCusp

open Langlands

lemma trivialWitness :
    Witness (HilbDual.trivial («G» := G)) (fun _ => 1) := by
  have he (g : G) :
      l2Corr (fun _ => 1) g = (autoMeasure 1 F).real Set.univ := by
    simp [l2Corr]
  refine ⟨continuous_const, fun _ _ => rfl, fun _ => ⟨1, norm_one, fun _ => (one_mul _).symm⟩,
    memLp_const _, ?_, ?_, ?_⟩
  · intro a b e ha hb; omega
  · refine ⟨(Real.sqrt ((autoMeasure 1 F).real Set.univ) : ℂ), funext fun g => ?_⟩
    rw [he]
    change inner ℂ (_ : ℂ) (Real.sqrt _ : ℂ) = _
    rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt]
    exact measureReal_nonneg
  · rw [he, Complex.ofReal_ne_zero]
    exact (ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
      (measure_ne_top _ _)).ne'

def trivial : UCusp F 1 where
  base := HilbDual.trivial
  occurs := ⟨_, trivialWitness F⟩

lemma base_trivial : (trivial F).base = HilbDual.trivial := rfl

lemma central_trivial : (trivial F).central = 1 := by
  apply HeckeChar.onIdele_injective
  rw [central_onIdele, base_trivial, HeckeChar.onIdele_one]
  refine ContinuousMonoidHom.ext fun z => Units.ext ?_
  apply HilbDual.central_eq_of_iso _ (σ := HilbRep.trivial G)
  · exact (HilbRep.isIso_rep_mkDual HilbRep.trivial_unitary HilbRep.trivial_irred).symm
  · exact fun _ => (one_smul ℂ _).symm

variable {F}

/-- Rank-one cusp attached to a unitary Hecke character. -/
def ofChar (χ : HeckeChar F) (hχ : χ.IsUnitary) : UCusp F 1 :=
  (trivial F).twist χ hχ

lemma central_ofChar (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    (ofChar χ hχ).central = χ := by
  rw [ofChar, central_twist, central_trivial, pow_one, one_mul]


lemma central_injective : Function.Injective (central (n := 1) (F := F)) := by
  intro π σ h
  apply UCusp.ext
  apply HilbDual.eq_of_isIso
  obtain ⟨x, hx⟩ := exists_ne (0 : π.rep)
  obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (x := (0 : σ.rep))).mpr (norm_nonneg x)
  rw [Metric.mem_sphere, dist_zero_right] at hy
  refine HilbRep.isIso_of_coeff π.unitary σ.unitary π.irred σ.irred (y := y) hx (fun g => ?_)
  rw [← scalar_det_fin_one g, π.ρ_scalar, σ.ρ_scalar, h,
      inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, hy]

lemma ofChar_central (π : UCusp F 1) : ofChar π.central π.central_unitary = π :=
  central_injective (central_ofChar _ _)

end UCusp

end OAI.NumberTheory.Langlands
