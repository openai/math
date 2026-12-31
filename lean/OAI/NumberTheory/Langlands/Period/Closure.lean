module

public import OAI.NumberTheory.Langlands.RingFacts
public import OAI.ArithmeticGeometry.Langlands.CompleteUnramMap
public import OAI.NumberTheory.Langlands.PeriodRealization
public import OAI.ArithmeticGeometry.Langlands.FF.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Build.St
import OAI.NumberTheory.Langlands.Period.Build.Affine
import OAI.NumberTheory.Langlands.Period.Build.Orbit
import OAI.NumberTheory.Langlands.Period.Build.Unram
import OAI.NumberTheory.Langlands.BdR.SmoothProof
import OAI.ArithmeticGeometry.Langlands.Sen.TateZeroClosure

/-!
# Canonical period rings

Closure for the period-ring interface. Open with
`open scoped OAI.NumberTheory.Langlands.Period.Canonical`.

This module has heavy dependencies; import only in other closure modules.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Period

open ArithmeticGeometry.Langlands

open scoped FF.Canonical

attribute [local instance] Sen.tateH0

private abbrev upgrade [PeriodRings] [M : PeriodRingModel] [PeriodRealization] :
    PeriodRingFacts :=
  { M with
    st_injective := Build.st_injective
    unram p _ := Build.unram p
    map_unram := Build.map_unram
    phi_root := Build.phi_root
    smooth := BdR.smooth_of_tate
    unram_of_fraction := Build.unram_of_fraction
    fundamental := Build.fundamental
    constants := Build.constants
    phi_sub := Build.phi_sub
    orbit := Build.orbit }

namespace Canonical

public theorem construction :
    ∃ (R : PeriodRings) (M : @PeriodRingModel R), Nonempty (@PeriodRealization R M _ _) := by
  exact Build.exists_model

/-- Our choice of period rings. -/
public scoped instance rings : PeriodRings := construction.choose

public theorem package :
    ∃ F : PeriodRingFacts, Nonempty (@PeriodRealization _ F.toPeriodRingModel _ _) := by
  obtain ⟨M, ⟨r⟩⟩ := construction.choose_spec
  exact ⟨@upgrade _ M r, ⟨r⟩⟩

/-- Basic theorems on these rings. -/
public scoped instance facts : PeriodRingFacts := package.choose

public scoped instance realization : PeriodRealization := package.choose_spec.some

public scoped instance unramMap : CompleteUnramMap := by
  exact Build.completeUnramMap

end Canonical

end OAI.NumberTheory.Langlands.Period
