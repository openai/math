module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Passive

import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# One donor as its own horizontal layer

The passive recording wires can directly play the horizontal role.
Use the agenda of that same outpost. We allow a relative shift of the
horizontal price schedule.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable [VelocityKit.{0}]

namespace Donor

variable (D : Donor W)

/-- Outfit for a horizontal role on this donor. -/
abbrev Suit := RankDress D.out.sys.op W.M

abbrev seat (d : D.Suit) : Seat W := ⟨_, d⟩

@[instance_reducible]
def single (d : D.Suit) (face : Face)
    {y : ℕ → S.QuakeShape} (t : Terrain D.l y)
    (sched : Schedule S.clock) (offset : S.Leg → ℝ) : Pulp W where
  toDonor := D
  seat := D.seat d
  turn := .id _
  face := face
  ask :=
    { agenda := (D.act.ask t).agenda
      scale := (W.bg.fuel S).regulator sched }
  sched := sched
  y := y
  t := t
  offset := offset

/-- Supply for the passive single-donor appointment. -/
structure SelfService : Prop where
  suit : Nonempty D.Suit
  single (d : D.Suit) {face : Face}
      {y : ℕ → S.QuakeShape} {t : Terrain D.l y}
      {sched : Schedule S.clock} {offset : S.Leg → ℝ} :
    (D.single d face t sched offset).Fits →
    (D.single d face t sched offset).Viable

variable {face : Face} {y : ℕ → S.QuakeShape}

theorem fits_single (d : D.Suit) {t : Terrain D.l y}
    (sched : Schedule S.clock) (offset : S.Leg → ℝ)
    (ne : face.Nonempty) (fit : Terrain.Fits face t)
    (shift : ∀ a ∈ face, t.sched.relative a - sched.relative a = S.clock.shift offset 0) :
    (D.single d face t sched offset).Fits :=
  ⟨ne,fit,rfl,shift⟩

abbrev plain (d : D.Suit) (face : Face)
    {y : ℕ → S.QuakeShape} (t : Terrain D.l y) :=
  D.single d face t t.sched 0

theorem SelfService.plain {D : Donor W} (h : D.SelfService) (d : D.Suit)
    {t : Terrain D.l y} (ne : face.Nonempty) (fit : Terrain.Fits face t) :
    (D.plain d face t).Viable :=
  h.single _ (D.fits_single _ _ _ ne fit (by simp))

end Donor
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
