module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Priest
public import OAI.NumberTheory.Langlands.LatticeModifications.Entry
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat

/-!
# Tier A station issuance (Feast)

Set up a geometry on a single donor (`Solo.Donor`). Use `Priest` from
the Walk numerical solver (`Plaza.Pact`). Here we package usage at
a ribbon and opening salon (giving marker data). Get any suit,
license, and ticket on any appropriate pad; also clear pulses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall Moray Slam Dais

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

structure Feast (W : Palace S) where
  donor : Donor W
  g : Rise donor.l Unit
  s : Slate S
  e : Slam.Event s g
  offset : S.Leg → ℝ
  face : Face
  ribbon : Slam.Drop s
  salon : Salon g

namespace Feast

variable (X : Feast W)

structure Ready (D : Daylight S) (r : Reservoir) : Prop where
  safe : X.e.Safe D
  fits : X.ribbon.pair.face ⊆ X.face
  stock : X.salon.Stock r
  sparks : X.salon.flare.Sparks

abbrev atSalon (s : Salon X.g) (a : ℚ) : Vintner W where
  donor := X.donor
  g := X.g
  site := X.e.room X.ribbon s a
  face := X.face
  offset := X.offset

variable [VelocityKit.{0}]

abbrev Suit := X.donor.Suit

abbrev topic (d : X.Suit) : Topic W where
  P := (X.atSalon X.salon 0).stay d
  g := X.g
  s := X.s
  e := X.e
  ribbon := X.ribbon

variable [Reamp.{0}] [Serre.Available.{0}]

/-- **Tier A**. Suit, license, tickets at any ranked pad for **all**
windows, pulse clearance. For one immediate window at `X.salon` use
`Topic.has_window`. For one immediate ranked pad use
`Topic.Licensed.rank_main`. For Premium at Ticket with the full X width
palette (and Festival) use `Topic.Ticketed.premium`. -/
structure Offers (D : Daylight S) (r : Reservoir) : Prop where
  suit : Nonempty X.Suit
  license (d : X.Suit) : (X.topic d).Licensed D
  ticket (d : X.Suit) {I : Type} {U : UFrame I} (i : (X.topic d).Pad U) :
    (X.topic d).Rank i → ∃ R, (X.topic d).Ticketed D r none i R ∧
      ∀ {s a}, (X.topic d).Window D r s a →
        ((X.topic d).station s a i R).Open D r
  full (d : X.Suit) {s a} {I : Type} {U : UFrame I} (i : (X.topic d).Pad U) (R) :
    (X.topic d).Window D r s a →
      ((X.topic d).station s a i R).Full D r

variable {X} {D : Daylight S} {r : Reservoir}

theorem Ready.offers (h : X.Ready D r) (pr : Priest W r D) : X.Offers D r := by
  obtain ⟨a, ha⟩ := exists_between (X.salon.pantry.rate_pos D X.s.zone)
  have t := pr (X.atSalon X.salon a)
    (h.safe.play_fair X.ribbon h.stock h.sparks ha X.face h.fits)
  have opens (d : X.Suit) {I : Type} {U : UFrame I} (i : (X.topic d).Pad U)
      (rank : (X.topic d).Rank i) :
      ∃ R, ((X.topic d).station X.salon a i R).Open D r :=
    t.opens d i ((X.topic d).ci rank) (((X.topic d).apt_iff_rank i).mpr rank)
  have lic (d : X.Suit) : (X.topic d).Licensed D := by
    refine ⟨h.safe, h.fits, t.viable d, ?_⟩
    let := standardLaw
    obtain ⟨_, rank⟩ := (X.topic d).has_rank (t.viable d) StandardLaw.main_valid 0 le_rfl h.fits
    obtain ⟨_, op⟩ := opens d _ rank
    exact op.attained
  refine ⟨t.available, lic, ?_, ?_⟩
  · intro d I U i rank
    obtain ⟨R, op⟩ := opens d i rank
    have tk : (X.topic d).Ticketed D r none i R :=
      (lic d).ticketed r op.serves.bond op.punch
    refine ⟨R, tk, fun w => ?_⟩
    exact ⟨⟨(tk.serves w).toSite, op.booked⟩, op.punch⟩
  · intro d s b I U i R w
    exact (pr (X.atSalon s b)
      (h.safe.play_fair X.ribbon w.stock (@w.sparks) w.mem X.face h.fits)).full d i R

end Feast
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
