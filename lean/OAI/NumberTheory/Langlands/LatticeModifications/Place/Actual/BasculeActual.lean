module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Grilles
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Notch
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Sieve
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Membrane
import OAI.NumberTheory.Langlands.Low.Door.CloudSlit
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Slot

/-!
# Grilles are issued at every Actual plate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual

open Lander Rush Supply Emission
open scoped Ac WindowOp
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S} {p : Nat.Primes}

variable (m : Actual B p) (h : m.Polished) (s : g.Shop)

theorem grilles [VelocityKit.{0}] [Serre.Available.{0}] [NotchLaw]
    (l : S.Scope p) : (m.plate h s l).Grilles := by
  intro A y w W n c f t q hw le d b u pos x hx x' iso
  let M := m.membrane h s A Index
  have slit := (m.toPodium.gate h.back).slit_normalized frame hw le
  have les : Cloud.normalize w ≤ Cloud.normalize W := by
    have hw' := zero_lt_one.trans_le hw
    rw [Cloud.normalize_pos (hw'.trans_le le), Cloud.normalize_pos hw']
    exact le
  exact (M.pair _ _).sieve pos (fun _ hi => M.sifted frame les d hi slit) hx iso

end OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual
