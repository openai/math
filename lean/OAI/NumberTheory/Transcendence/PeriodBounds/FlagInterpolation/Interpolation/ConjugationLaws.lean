module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.Conjugation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Laws

/-!
# Proof of ConjugateFrameLaws
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts

open Filter Set Metric
open scoped Topology Matrix.Norms.Frobenius
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {Ω I : Type}

open Matrix LimitStates OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

public theorem ConjugateFrameLaws.of_prerequisites [FullBandLaws] : ConjugateFrameLaws where
  optics := by
    intro _ I _ _
    have eq : (signs I).map Int.cast = conjMatrix I := by
      ext
      simp [signs, conjMatrix_def, diagonal_apply]
    -- As for real_gauge.
    have real (d : I → ℝ) : (scaleD d).map (starRingEnd ℂ) = scaleD d := by
      ext
      simp [scaleD, diagonal_apply, apply_ite (starRingEnd ℂ)]
    refine ⟨eq,?_,?_,?_,?_⟩
    · intro A _ _ t J x
      constructor
      · rw [StateSpace.conj, ←eq]
        exact StateSpace.restrict_int _ _ _
      · intro d u
        rw [StateSpace.conj_wire (((isUnit_iff_isUnit_det _).mp u).ne_zero),real]
    · exact fun _ _ => ⟨fun _ => ⟨_,run_inv' _ _⟩,isometry_run _,PreservesInterpolation.wMap_run _⟩
    · intro Ω B _ t H
      have band (x : ComplexBand B t I) : x.conj.onBand H =
          (x.onBand H).relabel (fun i => (flipBand I (H i)).toEquiv) := by
        rw [FullBand.conj_eq_act, ← eq]
        exact FullBand.onBand_int _ H _ _
      refine fun x => ⟨band x, fun {d} u => ?_⟩
      have e : returnToLattice d x.conj = (returnToLattice d x).conj := by
        unfold returnToLattice
        rw [FullBand.conj_wire u]
        simp_rw [real]
      exact ⟨e, by unfold bracket; rw [e,band]⟩
    · intro Ω B _ t S f ξ tr F G fits r
      simp_rw [front,hold,FullBand.conj_inf,tr.conj_bulb,tr.conj_veil,
        f.reflect _ fits (reflect_fits r fits) r]
      exact ⟨rfl,rfl⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts
