module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.PS
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations of a power series ring

Here in the CNL setting, with finitely many variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

variable {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    {σ : Type} [Finite σ]

/-- There is a derivation taking any prescribed values on variables.
Lift to translation by an auxiliary variable and take its linear coefficient. -/
theorem exists_derivation_ps (x : σ → MvPowerSeries σ O) :
    ∃ d : Derivation O (MvPowerSeries σ O) (MvPowerSeries σ O), ∀ i, d (X i) = x i := by
  let A := MvPowerSeries σ O
  let y (i : σ) : MvPowerSeries Unit A := C (X i) + C (x i) * X ()
  have hy i : constantCoeff (y i) = X i := by simp [y]
  obtain ⟨f, -, hf⟩ := exists_evalPS (Algebra.ofId O _) y
    (fun i ↦ by rw [ps_mem_iff, hy]; exact X_mem i)
  have he : (constantCoeffAlgHom Unit A O).comp f = AlgHom.id O A := by
    apply ps_ext
    · intro a
      rw [← algebraMap_ps_apply, AlgHom.commutes, AlgHom.commutes]
    · intro i
      rw [AlgHom.comp_apply, hf, constantCoeffAlgHom_apply, hy]; rfl
  have hc a : PowerSeries.constantCoeff (f a) = a := DFunLike.congr_fun he a
  let D : A →ₗ[O] A := ((PowerSeries.coeff 1).restrictScalars O).comp f.toLinearMap
  refine ⟨Derivation.mk' D ?_, ?_⟩
  · intro a b
    change PowerSeries.coeff 1 (f (a*b)) = _
    rw [map_mul, PowerSeries.coeff_one_mul, hc, hc, mul_comm _ b, mul_comm _ a, add_comm]
    rfl
  · intro i
    change PowerSeries.coeff 1 (f (X i)) = _
    rw [hf]
    change PowerSeries.coeff 1
      (PowerSeries.C _ + PowerSeries.C _ * PowerSeries.X) = _
    rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul]
    simp

end OAI.NumberTheory.Transcendence.Modularity.CNL
