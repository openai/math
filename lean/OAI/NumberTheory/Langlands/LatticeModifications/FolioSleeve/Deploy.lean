module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Buffet
public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Galley
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Rx

import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Tall
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor.Passage
import OAI.NumberTheory.Langlands.LatticeModifications.Silk

/-!
# Sleeve deployment

Follow `../Solo/Issue` and `awake_of_entertains` in `../Solo/Active`,
but here use the tour to get `Menu`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open ArithmeticIntersections Arith Supply Solo CloudKitchen
open ArithmeticShtukas.Vitrine

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [Reamp.{0}]
  {W : Palace S}
  {I : Type} {U : UFrame I}

open Costume Couture Filter

variable [Serre.Available.{0}] [RankQuotients.{0}] [TicketKit] [VelocityKit.{0}]
  [W.Installed] [W.Equipped]

theorem place (gal : Galley W) (P : Pulp W) (ok : P.Viable)
    {p : Shears U} (un : p.pair.Under P.face) :
    Menu (P.seat.actors I) (fun _ => ()) S.clock.totalDim (P.patch I) p.pair
      (excipients P p) := by
  have tl : Tall P.seat.actor () :=
    tall W.foundryReady (((W.silk_actual ..).of_emb P.turn).keyed _)
  let Y : UFrame ℝ := ⟨Ultrafilter.of atTop⟩
  let V := U.bind (fun _ => Y)
  let b : U.Branch V := .left _ _
  let w : (Σ _ : I, ℝ) → ℝ := Sigma.snd
  have far : b.Far w := .of_forall fun _ _ h => Ultrafilter.of_le atTop h
  have fit := ok.fits.const V
  obtain ⟨_,fest⟩ := gal _ P.strong P.e P.l
  intro d m L
  exact fest.menu (fun _ => tl) un (ok.toFits.fueled U) (ok.can un)
    (P.entertains P.wideDone b far) (ok.passage b un)
    (far.lim.eventually (eventually_ge_atTop 1)) le_rfl fit.season (ok.toFits.brief b)
    (fit.seasonAfter ..)

theorem buffeted [Dust.ChartKit] [TwillLaw] [LagoonLaw]
    (gal : Galley W) (bias : Nonempty (Bias W.B.R)) : Buffet W where
  bias := bias
  helps P _ _ p _ _ b viable dim _ rd := by
    have un := pair_under rd.under
    have menu : Menu _ _ _ _ _ _ := place gal P viable un
    rw [← dim] at menu
    obtain ⟨n,R,w⟩ := menu p.scheme.arity (fun j => ¬ p.scheme.Color j)
      (Finset.singleton_nonempty _) p.sub rd.ok (lace_correct W.toWarehouse b)
      (fun _ o => ite_eq_right o)
    exact ⟨n,R,w.toReceipt,qualifies (un.valid.tempo _ p.spine) w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
