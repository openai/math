module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AuxiliaryStabilization

/-!
# Coordinate changes after auxiliary saturation

Passive pin for **all active changes**, so may use the AdmissibleGate formalism
also for them. Centered modulo a common scalar shift.
See JarMoves. Cf. the Schanuel matrix action after stabilization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

variable {ι : Type} [OperatorBounds]

namespace Twist

/-- Witness the action formula at one size. -/
structure Curtain (C : PriceSystem ι) {X Y : Safe C.mood}
    (g : Twist X Y) (k : X ⇝ Y) (s : ℝ) : Prop where
  active : g.Active C
  eq (x : Hall C X) : g.act C active x = shift (run k x) s

/-- Witness a replacement *valid with spectators*. -/
structure SupportedAction (C : PriceSystem ι) {X Y : Safe C.mood}
    (g : Twist X Y) (k : X ⇝ Y) (s : ℝ) : Prop extends Curtain C g k s where
  more (Z : Safe C.mood) :
    Curtain C (g.par (ident Z)) (k ⨷ idG) s

end Twist

/-- Assembly premise (active changes admit a veil). -/
class ExtendsActions : Prop where
  veil {ι : Type} [OperatorBounds] {C : PriceSystem ι} {X Y : Safe C.mood} {g : Twist X Y} :
    g.Active C → ∃ k s, g.SupportedAction C k s

variable [Stabilize.{1,1}]

open Classical in
def Twist.sal (C : PriceSystem ι) {X Y : Safe C.mood}
    (g : Twist X Y) (_hg : g.Active C) {S} (x : AuxiliaryCompletion C S X) : AuxiliaryCompletion C S Y :=
  if v : ∃ k s, g.SupportedAction C k s then
    shift (run v.choose x) v.choose_spec.choose
  else AuxiliaryCompletion.o C S Y

def Mov.sal (C : PriceSystem ι) {X Y : Safe C.mood}
    (g : Mov X Y) {S} (x : AuxiliaryCompletion C S X) : AuxiliaryCompletion C S Y :=
  g.toTwist.sal C (g.active C) x

end OAI.NumberTheory.Transcendence.PeriodBounds
