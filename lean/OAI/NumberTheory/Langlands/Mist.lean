module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmberDusk
public import OAI.NumberTheory.Langlands.Monsoon
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.Sq.SqSquare
import OAI.NumberTheory.Langlands.LengthRanked

/-! Slack estimate moved across a fleet. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

lemma ArithmeticShtukas.Sparks.AtMost.subtract {I : Type} {U : UFrame I} {f g : I → ℝ} {x y : ℝ}
    (h : AtMost U f x) (k : Filter.Tendsto g U.f (nhds y)) {e}
    (r : ∀ᶠ i in U.f, g i - f i ≤ e) :
    y - x ≤ e := by
  apply le_of_forall_pos_le_add
  intro δ p
  have w : y ≤ e + (x + δ) :=
    le_of_tendsto k ((h (x+δ) (lt_add_of_pos_right _ p)).mp
      (r.mono fun _ a b => (sub_le_iff_le_add.mp a).trans (add_le_add le_rfl b)))
  rwa [sub_le_iff_le_add, add_assoc, add_comm δ]

namespace LatticeModifications.Socket

open Combinatorics.Langlands
open scoped Ac

variable {B : Bench} (s : Socket B) {X Y Z D E : B.N} (τ : s.Watch)

abbrev mist (S S' : s.Jar X) (H H' L L' : s.Jar Z) :=
  gap H H' + (gap L' L + gap H' H) +
    (gap S' S + (gap L L' + gap H H'))

lemma gap_night (H L H' L' : s.Jar Z) :
    gap (s.night τ H L) (s.night τ H' L') ≤ gap L L' + gap H H' :=
  (gap_sup₂ ..).trans (add_le_add le_rfl (Mor.gap_push ..))

lemma misty (m : Mor (X ⊗ₒ Y) Z) (f : Mor D (Y ⊗ₒ E)) (i : B.rank D = 1) (o : B.rank E = 1)
    (S S' : s.Jar X) (H H' L L' : s.Jar Z) :
    s.slack m f S H (s.night τ H L) ≤
      s.slack m f S' H' (s.night τ H' L') + s.mist S S' H H' L L' := by
  unfold slack mist
  have t := s.spark_le m f i o S' S (s.night τ H' L') (s.night τ H L)
  linarith only [t, gap_triangle H H' (s.night τ H' L'),
    gap_triangle H (s.night τ H' L') (s.night τ H L),
    s.gap_night τ H L H' L', s.gap_night τ H' L' H L]

end LatticeModifications.Socket
namespace ArithmeticShtukas.Yard.Fleet

open scoped Ac _root_.Topology
open LatticeModifications Coat Cloud PIT Filter

variable [Wires.ExtensionKit.{0,0}]

variable (q : Fleet) (w : Height) {u h v : Grade} {R F : q.N}

abbrev Watch := (q.E.socket w).Watch
abbrev Hand := (q.A.socket w).Watch

def SetTo (t : q.Hand w) (τ : q.Watch w) :=
  ∀ X, q.load w X X (fun _ => t.app _) = τ.app (q.ev w X)

def mist (u v : Grade) :=
  (q.E.socket w).mist (q.rootHiD w u) (q.rootHiA w u) (q.rootHiD w v)
    (q.rootHiA w v) (q.rootLoD w v) (q.rootLoA w v)

def fare (t : q.Hand w) (v) : q.FareA w v :=
  fun _ => (q.A.socket w).depth t _

def gloom (τ : q.Watch w) (e : u+h=v) (g : q.Cannon h R F) :=
  (q.E.socket w).slack (q.R.mul e) g (q.rootHiD w u) (q.rootHiD w v)
    ((q.E.socket w).night τ (q.rootHiD w v) (q.rootLoD w v))

def shadow (t : q.Hand w) (e : u+h=v) (a : q.Ash h) (i) :=
  (q.A.socket w).dusk t ((q.gearA i).mul e) (a i).ray

variable {q w} {t : q.Hand w} {τ : q.Watch w}

lemma price_fare (l : q.SetTo w t τ) (v) :
    q.priceA w v (q.fare w t v) = (q.E.socket w).night τ (q.rootHiA w v) (q.rootLoA w v) := by
  unfold Socket.night rootLoA rootHiA priceA markA
  erw [← l (q.coeff v),sup_comm, ← (q.ferry w).push, ← (q.ferry w).sup]
  exact congrArg _ (funext fun i => ((q.CA i).cameo_square _ v t).pull_push ⊤)

lemma Watt.gloom {g : q.Cannon h R F} {loss} {a : q.Ash h} (k : q.Watt w g loss a)
    (l : q.SetTo w t τ) (e : u+h=v) {ε}
    (p : ∀ᶠ i in q.U.f, q.shadow w t e a i ≤ ε) :
    q.gloom w τ e g ≤ ε + q.mist w u v := by
  have r := (k.sparks e (fun _ => ⊤) (q.fare w t v)).subtract
    (q.payA w v (fun _ => ⊤) (q.fare w t v)) p
  rw [price_fare l] at r
  exact ((q.E.socket w).misty _ _ _ k.input k.output ..).trans (add_le_add r le_rfl)

end ArithmeticShtukas.Yard.Fleet
end OAI.NumberTheory.Langlands
