module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.LanderKit.Pack
public import OAI.NumberTheory.Langlands.CutsRealization
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GroundKit.Ground
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GearUp
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Reception
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Tide
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Pressing
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Auth.Shallow
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Kettle

/-!
# Packing via the civil window and hotel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander

open CategoryTheory.Langlands
open Filter Supply Costume
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] [VelocityKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {V : Vocalist R p C} {x : Tape P V.vox} {H : Fleet R p}

open Custodian FieldSetup.Scope

variable [SprintKit] [GroundKit]

variable {Pch : Legend.Patch l} {dimmer : Finset ℕ → ℝ → ℝ}

namespace Tape.Barrel

lemma earns (b : x.Barrel H)
    (pos : 0 < S.clock.totalDim) (emp : H.Employer Quake.InSeason Pch dimmer)
    {a : Shooting x U y} {f}
    (j : a.Slated f) : a.Earnings H Pch dimmer f where
  ground := GroundKit.ground (fun _ => b.auth.ready.toStaffed) (fun _ => b.civil)
    ⟨fun _ => j.pos, j.high⟩
  episodes := (j.raced.and (b.wired j)).mono fun i pair t w => by
    have r := pair.1 _ w
    have := r.day.ci
    apply r.episode b.auth pos (fun _ => ⟨b.civil.stock _, b.clear _⟩)
    have res := emp w.fits.inSeason (fun _ => b.member) (r.morning b.auth)
    rwa [eq_true pair.2] at res

lemma licenses [PrintedKit] (b : x.Barrel H)
    (pos : 0 < S.clock.totalDim) (emp : H.Employer Quake.InSeason Pch dimmer) :
    x.Licenses H Pch dimmer where
  earns := b.earns pos emp
  wages {_ _ _ a} _ j := (b.earns pos emp j.slated).wages j
    (a.run.printing b.auth.fueled (Deposited.of_season pos j.winter j.under)
      j.under.valid j.ok (.of_forall fun _ => b.auth.ready))

end Tape.Barrel

omit [GenericKit] [VelocityKit] in
theorem packedProof [PrintedKit]
    [GearUpKit] [ShopFloorKit] [MorningLaw] [Dust.ChartKit] [CableKit]
    [RoundKit] [HasRealizations.{0}] [RankQuotients.{0}] [Kiln.Flue] [Kiln.Thermostat] :
    LanderKit where
  pack b pos per winter := by
    have dock := Plate.docks b.auth.general b.auth.ready
    have cafe := (b.hotel pos per winter).cafe dock
    exact ⟨b,b.licenses pos winter.employer,
      b.auth.house_of dock (cafe.ignitor b.auth.costumer),cafe⟩

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
