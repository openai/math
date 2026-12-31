module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Patio
public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip

import OAI.NumberTheory.Langlands.LatticeModifications.Silk

/-!
# Issuing the Patio policy
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}
  [W.Installed] [W.Equipped] [Desk W]

theorem patio [CableKit] [Vacuum.VacuumKit]
    (cafe : ∀ D : Donor W, (D.plate D.pol).Cafe (W.bg.fuel S)) :
    Patio W where
  keyed P := ((W.silk_actual ..).of_emb P.turn).keyed _
  fluid {P I U} _ _ _ v r := by
    let Y : UFrame ℝ := ⟨Ultrafilter.of atTop⟩
    let V := U.bind (fun _ => Y)
    let b : U.Branch V := .left _ _
    let w : (Σ _ : I, ℝ) → ℝ := Sigma.snd
    have far : b.Far w := .of_forall fun _ _ h => Ultrafilter.of_le atTop h
    have fit := v.fits.const V
    have bloom := W.bloom (cafe _) v.duty.warm (v.duty.done far) fit.season le_rfl
      (far.lim.eventually (eventually_ge_atTop _))
      r.under (v.toFits.fueled U) (v.passage b r.under) (v.toFits.brief b) (fit.seasonAfter b _)
    exact bloom.fluid r.ok r.ne r.covers

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
