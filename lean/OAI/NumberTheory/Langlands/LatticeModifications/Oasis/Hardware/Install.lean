module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Projection
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Relight
import OAI.NumberTheory.Langlands.LatticeModifications.OasisMeasure

/-!
# Install a gate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}

variable [VelocityKit.{0}] [Serre.Available.{0}]
  {D : Daylight S} {R : Rig s o l} {g : Dial l a}

open Lander Cuisine.Tide

theorem Hardware.gate [SprintKit] (h : Hardware D R) (warm : R.plate.Warm (B.fuel S))
    (ready : ∀ {I : Type} {U : UFrame I} {x : Slab o l a U} {W},
      x.Licensed D R.ask g → Running U W →
        Ready U (R.button W) (fun _ => S.clock.totalDim) g.pair x.m) :
    Gate D R g := by
  have service : Kindling D o l a := fun f p => h.lights.settles f p
  refine ⟨h,service.pavilion,?_⟩
  intro I U x lic
  obtain ⟨_,_,season,_⟩ := lic.pass.under
  have d := warm.hearth season (e := fun _ => 1) (.of_forall fun _ => le_rfl)
  have meter : x.Meter (B.fuel S) := lic.meter (q := B.fuel S) rfl d.fueled
  exact ⟨lic,meter,service.ignite lic,fun r => h.festival lic meter r (ready lic r)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
