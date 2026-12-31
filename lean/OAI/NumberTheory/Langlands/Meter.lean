module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Gear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Ordered.Order

/-!
# Uniform climb threshold

Syntax for clearance estimates. Constants are chosen from the tariff card
and color bounds alone; in particular they are not selected looking at
terminal objects or rooms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open LatticeModifications Clearance

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

namespace LatticeModifications.Clearance.TariffCard

variable (t : TariffCard) (D : Domain c)

def key : Peak.Key :=
  Peak.Climb.key (2*c.totalDim) c.totalDim t.C D.μ

def meter :=
  Sweep.gear c.totalDim (t.key D)

end LatticeModifications.Clearance.TariffCard

namespace ArithmeticShtukas.Latitude.Ordered

variable {D : Domain c} {t : TariffCard}
variable (o : Ordered D t) (pos : 0 < c.totalDim)
include o pos

lemma key : (t.key D).OK :=
  Peak.Climb.key_ok pos (by omega) (by exact_mod_cast o.C_pos)

lemma meter : (t.meter D).OK :=
  Sweep.gear_ok _ (o.key pos)

end ArithmeticShtukas.Latitude.Ordered

end OAI.NumberTheory.Langlands
