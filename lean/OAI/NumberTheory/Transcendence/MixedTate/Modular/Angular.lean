module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.KernelDescent
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-!
# The angular form

Here this means the holomorphic one: `dlog / τ`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Kernel

open Analytic Form Elliptic

/-- Angular form. -/
def angular : QForm (Gm ℚ) :=
  tatePeriod⁻¹ • dlog (fun x => (Gm.ptEquiv Qc x : ℂ))
    (fun _ _ => regAt_complexUnits_iff.mp (Gm.regAt_ptEquiv _)) (fun _ _ => Units.ne_zero _)

theorem angularDeg : angular.HasDeg 1 := (hasDeg_dlog ..).smul _

theorem d_angular : d angular = 0 := by
  rw [angular, map_smul]
  exact smul_eq_zero_of_right _ (d_dlog ..)

end OAI.NumberTheory.Transcendence.MixedTate.Kernel
