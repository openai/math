module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Money
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Circuit

/-!
# The trip to a canonical episode

Here the uniformity argument is packaged without requiring an
episode, just the standing, uniformity and travel within it, and
the far-branch hop in.

* Room and travel are bare.
* If given an agreement, this information already allows paid
  travel and return. Crucial: not only the deck calendar but also
  the Shift used for travel is specified by the appointment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open ArithmeticIntersections Arith ArithmeticShtukas Choreo Supply Emission Filter
open Cuisine Primetime Stereo Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable [VelocityKit.{0}]

variable [Reamp.{0}] [Serre.Available.{0}]

variable (P : Stay W) {a : S.QuakeShape}
variable (t : Terrain P.l (fun _ => a)) (θ : Tune P.l a) (j : ℚ)
variable (pol : P.act.Polished)

variable {P t θ j pol}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {o : Bool → P.seat.Opals} {z : Zoom θ.pair Z}

variable {I J : Type} {U : UFrame I} {V : UFrame J} {w : J → ℝ}

local notation "Rows" => Theme.Records (P.script.theme J)
local notation "StayYr" => P.seat.years I
local notation "ShootYr" => Rush.Film.years (P.film pol) w
local notation "Voucher" n:max => Recipe V (Years.lamp ShootYr n) Z
local notation "Mains" => P.seat.dials I
local notation "Keys" => Lander.Plate.buttons (P.plate pol) w
local notation "deg" => (fun (_ : ℕ) => S.clock.totalDim)
local notation "tier" => θ.high j
local notation "A" => P.pulp t


variable (P pol Z V w) in
structure Resort where
  free : Deck V → Rows → Prop
  step : Deck V → Rows → Deck V → Rows → Prop
  deck : Deck V
  pad : Rows
  high : Deck V → ∀ n, Voucher n → Prop

namespace Resort

variable (E : Resort P pol Z V w)

variable (t θ j) in
structure House : Prop where
  canon : E.free E.deck E.pad
  act {d n} : E.free d n → (A).ActDeck θ.pair.face d n w
  uniform (Q : Deck V → Rows → Prop)
      (rise : ∀ {d m e n}, E.step d m e n → (Q d m ↔ Q e n)) :
    ∀ {d n}, E.free d n → (Q d n ↔ Q E.deck E.pad)
  src {d m e n} : E.step d m e n → E.free d m
  dst {d m e n} : E.step d m e n → E.free e n
  available {d n} : E.free d n → ∃ v, E.high d n v
  room {d n v} : E.free d n → E.high d n v → Room tier Keys deg v
  stair {d m e n v v'} :
    E.step d m e n → E.high d m v → E.high e n v' → Stair tier Keys deg v v'
  incl {d m e n} :
    E.step d m e n → ∀ i, (ShootYr).Incl V Keys deg (subface θ.pair i) m n 1

variable (t θ j) in
structure Trip {m} (d : Deck U) (r : Recipe U ((StayYr).lamp m) Z) : Prop where
  rank : (A).RankDeck θ.pair.face d m
  room : Room tier Mains deg r
  reach : ∃ b : U.Branch V, ∃ e n, b.Far w ∧ E.free e n ∧
    ∀ v, E.high e n v → Hop tier ((A).shift pol b w) (P.vol^2) Mains Keys deg r v

variable {E}
variable {d : Deck U} {m} {r : Recipe U ((P.seat.years I).lamp m) Z}

lemma House.returning (H : E.House t θ j) (T : E.Trip t θ j d r)
    {goal : Prop} (Q : ∀ n, Voucher n → Prop)
    (once : ∀ v, E.high E.deck E.pad v → Q E.pad v)
    (ride : ∀ {b : U.Branch V} {e n v}, b.Far w → E.free e n → E.high e n v →
      Hop tier ((A).shift pol b w) (P.vol^2) Mains Keys deg r v → Q n v → goal)
    (step : ∀ {e n e' n' v v'},
      E.step e n e' n' → E.high e n v → E.high e' n' v' → (Q n v ↔ Q n' v')) :
    goal := by
  obtain ⟨b,e,n,far,free,reach⟩ := T.reach
  obtain ⟨v,vh⟩ := H.available free
  have stable : ∀ {e n e' n'}, E.step e n e' n' →
      ((∀ v, E.high e n v → Q n v) ↔ ∀ v, E.high e' n' v → Q n' v) := by
    intro e n e' n' move
    constructor
    · intro h v vh
      obtain ⟨u,uh⟩ := H.available (H.src move)
      exact (step move uh vh).mp (h u uh)
    · intro h v vh
      obtain ⟨u,uh⟩ := H.available (H.dst move)
      exact (step move vh uh).mpr (h u uh)
  exact ride far free vh (reach v vh)
    ((H.uniform (fun e n => ∀ v, E.high e n v → Q n v) stable free).mpr once v vh)

lemma House.passenger (H : E.House t θ j) (T : E.Trip t θ j d r)
    {R : Passenger W.bg.N.op Z} (fixed : Holds tier R)
    (once : ∀ v, E.high E.deck E.pad v → R ShootYr V E.pad v) :
    R StayYr U m r := by
  apply H.returning T (R ShootYr V) once
  · intro b e n v _ free vh move
    exact fixed.hop T.room (H.room free vh) move
  · intro e n e' n' v v' step h h'
    exact fixed.stair (H.room (H.src step) h) (H.room (H.dst step) h') (H.stair step h h')

open Cuisine.Terminus

local notation "SeatPair" => (fun i => P.seat.lights (o i) I)
local notation "CanonPair" => (fun i => Pulp.glimmer A pol (o i) w)

variable [Gusts W] [Dust.ChartKit] [W.Installed] [W.Equipped] [RankQuotients.{0}]
variable [Tide.Coast]

lemma House.lease (law : Whistle) (ferry : RenewLaw)
    (duty : (A).Duty pol)
    (H : E.House t θ j) (T : E.Trip t θ j d r)
    (ag : Agreement P t θ j pol o z)
    (once : ∀ v, E.high E.deck E.pad v →
      PairRoom z Keys deg v CanonPair → PairTreaty z v CanonPair 1) :
    PairTreaty z r SeatPair ((P.vol^2)⁻¹) := by
  have rooms : ∀ {e n v}, E.free e n → E.high e n v → PairRoom z Keys deg v CanonPair :=
    fun hf hv => ag.actRoom duty (H.act hf) (H.room hf hv)
  apply H.returning T (fun _ v => PairTreaty z v CanonPair 1)
    (fun v hv => once v hv (rooms H.canon hv))
  · intro b e n v far free vh edge
    have root := ag.seatRoom duty T.rank T.room
    have pos : 0 < P.vol ^ 2 := pow_pos (A).vol_pos _
    have hop := ag.hop duty far pos edge
    exact (hop.treaty law ferry root (rooms free vh) (mul_inv_cancel₀ pos.ne')).mpr
  · intro e n e' n' v v' step h h'
    have s := ag.step duty (H.stair step h h') (H.incl step)
    exact s.treaty law ferry (rooms (H.src step) h) (rooms (H.dst step) h')

end Resort
end OAI.NumberTheory.Langlands.LatticeModifications.Lease
