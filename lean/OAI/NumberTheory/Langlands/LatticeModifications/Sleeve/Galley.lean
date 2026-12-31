module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Depot
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Van
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Pod
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.EarnAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerWindow
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.TellerBurst
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Pigment
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-!
# Unary essentials from year grants
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Emission Teller Cuisine Tide

/-- Bare-year salary input. -/
def SalaryKit [Serre.Available.{0}] :=
  ∀ {C : Ac.{0}} [Tensor C] {I : Type} {T : Theme I} {x : Years C T} {U : UFrame I} [U.CI]
    {m : T.Records} {b : x.Buttons} {j} {F},
    Primed U b j F m →
    ∃ vol, Calories (m.station U F) (x.lamp m) vol ∧ Salad (m.station U F) (x.lamp m) vol

variable {C : Ac.{0}} [Tensor C] {T : Theme I} {x : Years C T} {U : UFrame I}
    {m : T.Records} {q : x.Wide} {v : Van (x := x) U m q P} {c : Census}

abbrev twin (P : Site l y) : Stereo.Twin := ⟨P.s.x,P.s.y,P.X,P.Y⟩

/-- Ready and at every head the chest deposit fits. -/
structure Galley (v : Van (x := x) U m q P) (c : Census) : Prop where
  good : P.Good
  ready : ∃ (b : x.Buttons), ∃ j, Tide.Ready U b j (twin P) m
  fit {H : Head P} : H.Good c → ∀ a X,
    ∃ b j, Deposit.Fits (x := x) (p := q) (m := m) (U := U)
      (v.cab.till H a X).deposit b j ∧ j (P.s.slot a) = S.clock.totalDim

namespace Galley
variable (k : Galley v c)
include k

lemma solo : (x.machine m).SoloSlot U := by
  obtain ⟨_,_,r⟩ := k.ready
  exact (r.onTokens.and r.split).mono fun _ z => Graded.soloSlot z.1 z.2

lemma calories : ∃ vol, Calories (v.cab.station P.F) v.cab.bare.lamp vol := by
  obtain ⟨_,_,r⟩ := k.ready
  exact r.xy.calories.imp fun _ => And.left

lemma wealth : Wealth (x.machine m) := by
  obtain ⟨_,_,r⟩ := k.ready
  obtain ⟨_,t⟩ := r.xy.age
  exact t.aboard.toFoundation.wealth

lemma full (i) : (v.cab.bare.lamp i).Full := by
  obtain ⟨_,_,r⟩ := k.ready
  obtain ⟨_,t⟩ := r.xy.age
  exact t.aboard.full i

variable [OpenWater] [HarborCore] [Deposit.EarnLaw] [Deposit.BillingLaw]

lemma foot {H : Head P} (good : H.Good c) (a X) :
    Underwritten (r := v.cab) (H := H) (a := a) X := by
  obtain ⟨b,j,t,d⟩ := k.fit good a X
  refine ⟨?_,t.toPosted,?_, t.window.honest.licensed, t.window.honest.regular.toRates⟩
  · have s : (P.side a).slots = {P.s.slot a} := by
      cases a
      · exact k.good.left
      · exact k.good.right
    exact t.dim.le.trans (by rw [Face.light,s,Finset.sum_singleton,d])
  · intro w n Y E f h
    exact t.earn ⟨w,fun _ => w,0⟩ f rfl h.setup h.authorized

lemma basics [Serre.Available.{0}] [U.CI] (kit : SalaryKit) (t : Spindle P)
    (good : t.H.Good c) : Essentials v.cab c where
  good := k.good
  solo := k.solo
  calories := k.calories
  unary := by
    obtain ⟨_,_,r⟩ := k.ready
    intro a; cases a
    · exact kit r.l
    · exact kit r.r
  wealth := k.wealth
  reckon a := by
    obtain ⟨_,_,u,_⟩ := k.fit good a (t.rig a)
    exact HarborCore.reckon u.aboard.sail.anchor
  foot := k.foot
