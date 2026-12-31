module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Barrel
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.WashInk

/-!
# Booth press commerce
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

open Cuisine
variable {r : Cab M P}

open Peak Rees LongBridge
variable [Serre.Available.{0}]

namespace Press
variable {e : Staff M} {j : Jubilee P} (T : Press r e j) (h : ℚ)

abbrev left (r : Cab M P) (j : Jubilee P) := (r.till j.H false j.X).deposit
abbrev right (r : Cab M P) (j : Jubilee P) := (r.till j.H true j.Y).deposit

@[instance_reducible]
def barrel : Barrel (r.station P.F) r.lamp (Worth.Mask S) where
  r := _
  S := _
  x := west r e j
  y := east r e j
  arena := j.arena r e.z
  duo := T.duo
  P := T.crest
  dial := T.dial
  booth := T.booth
  h := h

abbrev Log (r : Cab M P) (e : Staff M) (j : Jubilee P) := Bracket (west r e j) (east r e j)

def Runs (a : Bool) (l : Log r e j) (plates : Bool → Plate r.lamp) :=
  let s : Finset ℕ := {P.s.slot a}
  ∀ b, (wireMap r.U r.lamp (M.unblur s l.box)).push
      (ink r.U (M.blur s l.box) (plates b)) =
    (T.booth.chest l).vault.cut r.U l.box b

abbrev ClearRun (l : Log r e j) :=
  (T.barrel h).Open l ∧ (∀ᶠ i in r.U.f, (l.box.use i).Regular)

variable (wash : Wash r.U r.lamp r.bare.lamp)
    (recipe : Recipe r.U r.bare.lamp (Worth.Mask S))

/-- Tested press edition at the jubilee aperture. -/
structure Edition : Prop where
  capsule : Capsule T.B T.duo T.crest
    (left r j).teller.schedule (right r j).teller.schedule
  shiny (b : Slate r) (i : ℕ) :
    (T.barrel h).Shiny wash (b.plan recipe) i j.Ω
  runs_left {l : Log r e j} : T.ClearRun h l → l.right.yaw = 0 →
    T.Runs false l ((left r j).office.duo.cut l.left.yaw)
  runs_right {l : Log r e j} : T.ClearRun h l → l.left.yaw = 0 →
    T.Runs true l ((right r j).office.duo.cut l.right.yaw)
  dead {x z} : z ≤ j.Ω → ¬Thick z →
    Balanced (west r e j) (east r e j) x → ∀ {A m E c}, Slot (r.station P.F) A m x E c →
    (T.barrel h).Open ((ground _ _ x).bracket (.word A E)) →
      len _ (recipe.total z x (.word A E)).obj = 0
