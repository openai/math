module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Resort
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene

/-!
# House navigation from an episode troupe

Under Choreo Scala, any stationary episode is a fully functional
house.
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


/-- The resort above stationary widths. -/
abbrev summit : Resort P pol (Plaque S) (stage V) (ep).width where
  free := (ep).Open (P.film pol) θ
  step := (ep).Step (P.film pol) θ
  deck := {((ep).canon (P.film pol)).card}
  pad := ((ep).canon (P.film pol)).data
  high _ := by
    -- Isolate definitional comparison of recipe types.
    let H := (ep).High hu θ j
    exact H

variable {P t θ j pol k V w}
variable {D : Daylight S}

local notation "E" => summit P t θ j pol k V w

lemma summit_house (duty : (A).Duty pol)
    (air : (ep).OnAir D θ) (showing : (ep).Troupe hu θ j) :
    (E).House t θ j where
  canon := showing.canon
  act hf :=
    ⟨⟨joint_ne θ,hf.toUnder,hf.covers⟩,hf.ok,air.stage_pos⟩
  uniform := showing.uniform
  src step := step.src
  dst step := step.tgt
  available := showing.plays
  room _ h :=
    ⟨h.lo,h.ready,(by let := air.ci; infer_instance),h.active.live,h.active.switching⟩
  stair step h h' :=
    ⟨showing.inclines step,showing.stepHigh step h h'⟩
  incl step i :=
    step.incl (air.capped_sunrise duty.warm) (unary_ne θ i) (unary_sub _ _)

variable {I : Type} {U : UFrame I} {d : Deck U}
variable {m} {r : Recipe U ((P.seat.years I).lamp m) (Plaque S)}

variable (P t θ j pol k D d r) in
/-- Trip issuance to every far branch, including episode standing. -/
structure Invited : Prop where
  ci : U.CI
  invites {J : Type} {V : UFrame J} {w : J → ℝ} {b : U.Branch V} :
    V.CI → b.Far w →
      (fixedEp P t V w).OnAir D θ ∧ (summit P t θ j pol k V w).Trip t θ j d r

/- Extend the appointment-index years by fresh arbitrarily large
width, and (in the paid case) then by the beacon-selected Year
replacement on ℕ. This second binding is over all first years, not
on one chosen fiber. -/

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Reamp] [Serre.Available] in
private lemma fork {I : Type} (U : UFrame I) (ci : U.CI) {goal : Prop}
    (run : ∀ {J : Type} (V : UFrame J) (w : J → ℝ) (b : U.Branch V),
      V.CI → b.Far w → goal) :
    goal := by
  let fresh : UFrame ℝ := ⟨Ultrafilter.of atTop⟩
  let V := U.bind (fun _ => fresh)
  let b : U.Branch V := .left _ _
  refine run V Sigma.snd b ?_ ?_
  · exact (U.bindFst _).ci
  · exact .of_forall fun _ _ h => Ultrafilter.of_le atTop h

variable (pos : 0 < j) (duty : (P.pulp t).Duty pol) (scala : Scala D (shadehut P pol k))
variable (invite : Invited P t θ j pol k D d r)

include pos duty scala invite

lemma Invited.back
    {R : Passenger W.bg.N.op (Plaque S)} (fixed : Holds (θ.high j) R)
    (test : AtPeak P t θ j pol k D R) :
    R (P.seat.years I) U m r := by
  refine fork U invite.ci ?_
  intro J V w b ci far
  obtain ⟨air,T⟩ := invite.invites ci far
  have H := summit_house duty air (scala air pos)
  exact H.passenger T fixed (test V w air H.canon)

open Cuisine.Terminus

lemma Invited.lease [Gusts W] [Dust.ChartKit] [W.Installed] [W.Equipped]
    [RankQuotients.{0}] [Tide.Coast]
    (law : Whistle) (ferry : RenewLaw)
    {o : Bool → P.seat.Opals} {z : Zoom θ.pair (Plaque S)}
    (ag : Agreement P t θ j pol o z)
    (test : Signal P t θ j pol k D o z) :
    PairTreaty z r (fun i => P.seat.lights (o i) I) ((P.vol^2)⁻¹) := by
  refine fork U invite.ci ?_
  intro J V w b ci far
  obtain ⟨B,signal⟩ := test V w ci far.lim
  let c : V.Branch (V.bind B) := .left _ _
  have deep : (b.trans c).Far (w ∘ Sigma.fst) := far.post c
  obtain ⟨air,T⟩ := invite.invites (by infer_instance) deep
  have H := summit_house duty air (scala air pos)
  exact H.lease law ferry duty T ag (signal air H.canon)

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
