module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Deck
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far
public import OAI.NumberTheory.Langlands.LatticeModifications.Daybreak

import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Active dawn at the seat

From viability, warmth on the actual width plate, and tour permits
for going there. (Definition `Pulp.Awake`.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

open Filter

namespace Seat

variable [Reamp.{0}]
variable (x : Seat W)

abbrev tailor := x.dress.tailor W.seed W.test
abbrev actor := x.tailor.actor W.shop

abbrev year := x.actor.year ()
abbrev buttons := x.actor.buttons ()

abbrev years (I : Type) : Years W.bg.N.op (x.script.theme I) := fun _ => x.year
abbrev dials (I : Type) : (x.years I).Buttons := fun _ => x.buttons

abbrev actors (I : Type) : Costume.Yearly W.foundry.costumer (x.script.theme I) :=
  fun _ => x.actor

end Seat

namespace Pulp

variable (P : Pulp W)
  {I J : Type} {U : UFrame I} {V : UFrame J}

theorem vol_pos : 0 < P.vol := S.clock.vol_pos _

variable {P}

theorem Fits.brief (h : P.Fits) (b : U.Branch V) :
    Schedule.Briefing (fun _ => P.sched) b (fun _ => P.t.sched) P.face P.vol := by
  refine ⟨P.vol_pos, _, tendsto_const_nhds, .of_forall fun i a ha => ?_⟩
  apply Schedule.ratio_compare_lim (b := {(default : Badge) with col := a})
  rw [h.displacement a ha]
  exact tendsto_const_nhds

variable [VelocityKit.{0}]

variable {pol : P.act.Polished} {w : I → ℝ}

theorem Fits.dawn (ok : P.Fits)
    (warm : (P.plate pol).Warm (W.bg.fuel S))
    (wide : ∀ᶠ i in U.f, 1 ≤ w i) :
    ((P.film pol).years w).Dawn U ((P.plate pol).buttons w)
      (fun _ => S.clock.totalDim) (P.target I) P.face := by
  have fit := ok.fits.const U
  have h := warm.hearth fit.season wide
  refine ⟨ok.nonempty, h.fueled.flux _, fun hd => h.can hd (fun _ _ => fit.seasonIn _), ?_⟩
  intro d hd
  exact h.lights hd (fit.seasonIn _)

theorem ActDeck.age {g : Face} {d : Deck U} {m} (h : P.ActDeck g d m w)
    (ok : P.Fits)
    (warm : (P.plate pol).Warm (W.bg.fuel S)) :
    ((P.film pol).years w).Age U ((P.plate pol).buttons w)
      (fun _ => S.clock.totalDim) d g m :=
  (ok.dawn warm h.wide).age h.under h.ok h.ne h.covers

variable [Reamp.{0}]

structure Awake (P : Pulp W) : Prop extends P.Viable where
  ready : P.seat.actor.Ready
  dawn {I : Type} (U : UFrame I) :
    (P.seat.years I).Dawn U (P.seat.dials I)
      (fun _ => S.clock.totalDim) (P.patch I) P.face

theorem RankDeck.age {g : Face} {d : Deck U} {m} (h : P.RankDeck g d m)
    (ok : P.Awake) :
    (P.seat.years I).Age U (P.seat.dials I)
      (fun _ => S.clock.totalDim) d g m :=
  (ok.dawn U).age h.under h.ok h.ne h.covers

variable (P)

def Entertains (pol : P.act.Polished) : Prop :=
  let A := P.act.plate pol W.shop P.l
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} (b : U.Branch V) {w : J → ℝ},
    b.Far w → Lander.Entertains (P.seat.actors I) (fun _ => ()) b
      (A.actors J) (A.views w) (P.cable b)

theorem awake_of_entertains
    (ok : P.Viable) (ready : P.seat.actor.Ready)
    {pol : P.act.Polished}
    (warm : (P.act.plate pol W.shop P.l).Warm (W.bg.fuel S))
    (ent : P.Entertains pol) : P.Awake where
  toViable := ok
  ready := ready
  dawn {I} U := by
    let Y : UFrame ℝ := ⟨Ultrafilter.of atTop⟩
    let V := U.bind (fun _ => Y)
    let b : U.Branch V := .left _ _
    let w : (Σ _ : I, ℝ) → ℝ := Sigma.snd
    have far : b.Far w :=
      .of_forall fun _ _ h => Ultrafilter.of_le atTop h
    have fit := ok.fits.const V
    have hearth := warm.hearth fit.season (far.lim.eventually (eventually_ge_atTop 1))
    refine ⟨ok.nonempty, (ok.toFits.fueled U).flux _, ok.can, ?_⟩
    intro d hd
    exact hearth.transfer (fun _ => ready) le_rfl hd (ok.toFits.fueled U)
      (ent b far) (ok.passage b hd) (ok.toFits.brief b) (fit.seasonAfter b d.epoch)

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
