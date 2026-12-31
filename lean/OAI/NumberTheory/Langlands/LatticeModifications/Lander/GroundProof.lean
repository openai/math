module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GroundKit.Ground
public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.SocketPower
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Shade

/-!
# Ground proof from upstream kits
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander

open CategoryTheory.Langlands
open PIT Supply Emission Costume Custodian

lemma groundProof [SleeveKit] [LumenKit] [ActionRealization.{0}] : GroundKit where
  ground {I K _ E T a} staff civil op := by
    have civ (i) := (civil i).civil (op.pos i) (op.le i)
    have pow (i) : Nonempty (a.pay i).lamp.eye.Power := by
      obtain ⟨p,_⟩ := Socket.exists_power
        ⟨_,_,(civ i).fit.some⟩ (civ i).backlit
      exact ⟨p⟩
    have full (i) : (a.pay i).lamp.Full := {
      toGood := (civ i).good
      supply := (staff i).supply
      spread := (a.actor i).a.spread
      runs := pow i
      roof := (civ i).backlit.cover }
    have lit : a.Lit := fun i => Lamp.lit_power (civ i).good.rich (pow i).some
    have unit (i) := (civ i).unit
    have shade (i) := (civ i).shade
    refine {
      toOpen := op
      lit := lit
      full := full
      unit := unit
      shade := shade
      aboard age := paid_aboard shade full unit age
      width i := (civ i).width
      high i := (civil i).width ((op.pos i).trans_le (op.le i))
      sleeve := ?_
      acts := ?_ }
    · intro i
      refine SleeveKit.make (LumenKit.lumen (lit i) (civ i).good.rich (pow i).some)
        (civ i).valid ((civil i).stock _) ?_ (fun x y => (civil i).sal _ x y)
      exact (congrArg _ (civ i).width).trans (civ i).tau
    · intro t
      choose f hf using fun i => (civil i).tick (t i)
      exact ⟨f,fun _ i => tick _ ((civ i).valid.compat _) (hf i _ _)⟩

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
