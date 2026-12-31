module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Landmark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene.SoloCred
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Greeter
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AirTail

/-!
# Entering stationary episodes with Gig

The recipe-dependent input here is the Gig Crossing on a high
play through the ticket. Travel and staying within the episode do
not need further Gig technology.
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

open Cuisine.Tide

open Rush

variable (P : Stay W) {a : S.QuakeShape}
variable (t : Terrain P.l (fun _ => a)) (θ : Tune P.l a) (j : ℚ)
variable (pol : P.act.Polished)

variable [Reamp.{0}] [Serre.Available.{0}]

variable (k : Shade P pol)
variable {J : Type} (V : UFrame J) (w : J → ℝ)

open Anchor

local notation "A" => P.pulp t
local notation "hu" => shadehut P pol k
local notation "ep" => fixedEp P t V w


variable {P t θ j pol k V w}
variable {D : Daylight S}

variable {I : Type} {U : UFrame I} {d : Deck U}
variable {m} {r : Recipe U ((P.seat.years I).lamp m) (Plaque S)}
variable {b : U.Branch V}

local notation "pet" => P.role d m
local notation "booth" => P.booth t b
local notation "track" => Solo.Pulp.shift A pol (staged b) (w ∘ Sigma.fst)
local notation "deg" => (fun (_ : ℕ) => S.clock.totalDim)

private lemma edge (scene : P.Scene t θ j D) (rank : (A).RankDeck θ.pair.face d m)
    (h : (pet).Hosts booth w) {n} (ticket : (pet).Admits booth w n) :
    (track).Air (P.seat.dials I) ((P.plate pol).buttons (ep).width)
      deg θ.pair.face m n (P.vol ^ 2) := by
  have power : slotScale (booth).q θ.pair.face = P.vol ^ 2 := by
    have good := (scene.sky.sound_high scene.pos).good
    change slotScale P.vol _ = _
    simp [slotScale, good.slots, good.ne, pow_two]
  have g := h.air ticket (joint_ne θ) rank.covers
  rw [power] at g
  exact g

variable (P t θ j pol k D d r b w) in
def ReunionCross :=
  (pet).Hosts booth w →
  (ep).OnAir D θ →
  ∀ {n}, (pet).Admits booth w n →
    (ep).Open (P.film pol) θ ((pet).arrived booth) n →
    ∀ v, (ep).High hu θ j n v →
      ∀ plug : ((track).calendar.harbor θ.pair.face m n).Plugged,
        Cross plug (θ.high j).Wide r v

-- Explicit section argument order to avoid notation ambiguity.
variable [CableKit]

lemma via_gig
    (scene : P.Scene t θ j D) (greeter : Gig.Greeter W)
    (rank : (A).RankDeck θ.pair.face d m)
    (room : Room (θ.high j) (P.seat.dials I) deg r)
    (cross : ∀ {L : Type} {Y : UFrame L} {c : U.Branch Y} {w'},
      Y.CI → c.Far w' → ReunionCross P t θ j pol k w' D d r c) :
    Invited P t θ j pol k D d r where
  ci := room.ci
  invites {J V w b} ci far := by
    have h : (pet).Hosts (P.booth t b) w :=
      (greeter.backs scene.vi rank).hosts far
    have c := (scene.cred rank).extend b
    have air := h.onAir c
    refine ⟨air, rank, room, ?_⟩
    obtain ⟨n,ticket⟩ := h.admits
    have free := h.open_ticket c ticket
    refine ⟨staged b, _, n, far.post (stageStep _), free, ?_⟩
    have e := edge (pol := pol) scene rank h ticket
    intro v hv
    exact ⟨e,e.matches_calendar,e.ignited.stable.calendar,e.plugged,
      cross ci far h air ticket free v hv e.plugged⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
