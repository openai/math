module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Sealed.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Dimming
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.WashTap

/-!
# Peeling unary plates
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
variable {e : Staff M} {j : Jubilee P}

/-- Unary fee underlying the booth chest if the opposite yaw is empty. -/
def fee (l : Log r e j) : Bool → j.e.P.O.Fee
  | false => (r.till j.H false j.X).fee l.left.yaw
  | true => (r.till j.H true j.Y).fee l.right.yaw

/-- Displayed joint toll plate, high and low. -/
def label (l : Log r e j) (d : Bool) : Bool → j.e.P.O.Fee
  | false => fee l d
  | true => Pillar.addC (fee l d) r.W

def screen (l : Log r e j) (d : Bool) : Bool → Plate r.lamp :=
  fun b => (j.Q r).screen (j.e.toll d (label l d b))

def side (l : Log r e j) (d : Bool) : Bool → Plate r.lamp :=
  fun b => ((j.Q r).unary d).annual.plate 0 (label l d b)

omit [Serre.Available] in
lemma side_left (l : Log r e j) :
    side l false = (left r j).office.duo.cut l.left.yaw := by
  ext b : 1
  cases b <;> rfl

omit [Serre.Available] in
lemma side_right (l : Log r e j) :
    side l true = (right r j).office.duo.cut l.right.yaw := by
  ext b : 1
  cases b <;> rfl

variable {T : Press r e j} {h : ℚ} {l : Log r e j} {d : Bool}

/-- Chest awareness. -/
structure Shows (T : Press r e j) (l : Log r e j) (d : Bool) : Prop where
  valid : j.e.P.O.Valid (fee l d)
  vault : (T.booth.chest l).vault = screen l d

lemma Shows.runs [Fissure.Dimming] (g : (j.Q r).Operating)
    (s : (j.Q r).Sealed) (sw : T.ClearRun h l)
    (k : T.Shows l d) : T.Runs d l (side l d) := by
  have val b : j.e.P.O.Valid (label l d b) := by
    cases b
    · exact k.valid
    · exact k.valid.shift (g.basic.good d).sound (zero_le_one.trans g.scaled.width)
  let slots : Finset ℕ := {P.s.slot d}
  have w : Swarm r.wheel _ l.box := sw.1.swarm
  have we := g.aboard.wealth
  have book := w.toShoal.blur slots (by change (0:ℚ) ≤ 2; decide)
  intro b
  rw [k.vault]
  refine ink_post (s := r.wheel) (we.forms (book.onBook ?_)) (w.forms we)
    (Fissure.Dimming.pay (s.stock slots) (s.sale _ _ (val b)) w sw.2)
  intro c
  unfold Qty.onSlots
  split
  · exact w.white.nonneg c
  · exact le_rfl
