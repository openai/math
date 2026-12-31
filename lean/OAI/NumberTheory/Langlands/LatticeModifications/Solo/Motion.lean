module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Frame

/-!
# Hitching to the actual outpost

One movement throughout this appointment. Width-free: reel is the cable.
When speaking of a Rush.Hitch, motion argument is a unit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

abbrev Donor.post (D : Donor W) := W.poster D.p D.e

abbrev Donor.posts (D : Donor W) (w : J → ℝ) := D.post ∘ w

namespace Pulp

variable (P : Pulp W)

abbrev ray (J : Type) : J → P.seat.sys.Spec P.out.sys := fun _ => P.turn.spec

abbrev route (I J : Type) : Route I J P.seat.sys P.out.sys := fun _ => P.ray J

variable [Reamp.{0}]

abbrev tour (V : UFrame J) (w : J → ℝ) :=
  W.hall.tour P.seat.dress V (P.posts w) (P.ray J)

variable [VelocityKit.{0}] [Serre.Available.{0}]

abbrev hitch (pol : P.act.Polished) :
    Rush.Hitch Unit P.seat.year (P.film pol).year :=
  W.hall.visit P.seat.dress P.post P.turn

abbrev shift (pol : P.act.Polished) (b : U.Branch V) (w : J → ℝ) :
    Shift (P.seat.years I) b ((P.film pol).years w) :=
  W.hall.shift P.seat.dress b (P.posts w) (P.route I J)

theorem shift_cable (pol : P.act.Polished) (b : U.Branch V) (w : J → ℝ) :
    (P.shift pol b w).cable = P.cable b :=
  rfl

theorem hitch_shift (pol : P.act.Polished) (b : U.Branch V) (w : J → ℝ)
    (h : J → Unit) :
    (P.hitch pol).shift b h w = P.shift pol b w :=
  rfl

abbrev Done (b : U.Branch V) (w : J → ℝ) : Prop :=
  W.hall.Done P.seat.dress b (P.posts w) (P.route I J)

lemma entertains {pol : P.act.Polished}
    (dn : ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w},
      b.Far w → P.Done b w) :
    P.Entertains pol := by
  intro I J U V b w far
  filter_upwards [dn far] with i hi
  exact ⟨P.tour (b.over i) w, rfl, hi.permit⟩

/-- Credentials for ingress everywhere and a working stove on both sides. -/
structure Duty (pol : P.act.Polished) : Prop extends P.Awake where
  warm : (P.plate pol).Warm (W.bg.fuel S)
  tempo : Rush.tempo.Valid
  done {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w} :
    b.Far w → P.Done b w
  ignited {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w} :
    b.Far w → (P.shift pol b w).Ignited (P.seat.dials I) ((P.plate pol).buttons w)

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
