module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun
public import OAI.NumberTheory.Langlands.LatticeModifications.WageCore

/-!
# Call for earlier orders

Record which annual buttons 'win'. A calling Pod has **at most**
the Basis + Sun + square authorizations and a passive schedule via
winning each year button (against the specified unary fee).

This is the `Caller` side of Legacy honoring. Note the literal common
lamp assumption (and in particular its gauges, harmless if the
chosen unary economies use the same actual period). Marker units
*as such* needn't agree; we allow different marker scales on the
unary slots.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Filter


variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}

structure Caller (x : Pod S B) (L : Lamps B) where
  dim : ℕ
  win : Qty → x.P.Yaw → ∀ {Y}, Button B Y → Prop
  fee : Duplex L x.P.Yaw
  rays : x.P.Yaw → Sun B → Bool → Prop

namespace Caller
variable {x : Pod S B} {L : Lamps B} (c : Caller x L)

@[instance_reducible]
def office (mask : ∀ i, B.Mask i) : Office B x.P.Yaw :=
  { lamp := L, mask := mask, duo := c.fee }


@[instance_reducible]
def schedule : Schedule B x.P.Yaw where
  admits {n} φ {Y} _ f :=
    c.dim < n ∧
    x.edict.head.live φ.width φ.yaw ∧
    (∀ j, ∀ᶠ i in x.edict.st.U.f, (Y j i).Plain) ∧
    ∃ y : ∀ j, Button B (Y j),
      Plays x.edict.st f y ∧ ∀ j, c.win φ.width φ.yaw (y j)

structure Calls (mask) : Prop where
  shot {b p f} : x.orders.fired b p f →
    Stuck x.edict.st x.edict.head (c.office mask) b p f ∨ Sun.ShotOrder c.rays b p f
  apart {n} {d : Fin n → _} : x.orders.apart d → x.P.Squares x.P.bill d
  motion {n} {φ} {q : Motion B n} : x.orders.motion φ q →
    Blank x.edict.st (c.office mask) φ q ∨
    (c.schedule.orders x.edict.st).motion φ q ∨ Sun.MotionOrder x.edict.st.U c.rays φ q

end Caller
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
