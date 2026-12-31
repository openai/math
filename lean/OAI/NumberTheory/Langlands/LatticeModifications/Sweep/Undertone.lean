module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.LoftView
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Afterglow
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Whirl
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Interior fares remember the static edges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe Lab

lemma fare_display {C D : TriCat.{0}} {p : Price C} {q : Price D} {F : C ⥤ D}
    (h : p.Display q F) (v) : p.fare v = q.fare (F.obj v) := by
  simp [Price.fare,h.mass,h.charge,h.r]

variable [PricingAPI] {X : Dial} {d : ℕ} {ι : Type} {U : Test ι}
variable {C : DGCat.{0}} [Stable C]

lemma edge_fare [Test.TariffLaw] [Test.RFLaw] {a b : U.Packet} (P : Drum C)
    (r : ∃ d, U.Rich d)
    (u : U.rank a = 1) (w : U.rank b = 1) (l : U.label a = U.label b) (v) :
    P.P.fare ((U.atPacket _ a).obj v) = P.P.fare ((U.atPacket _ b).obj v) := by
  obtain ⟨_,h⟩ := r
  have f := (h.priced P.full).feasible
  rw [h.fare_packet (h := f) P.full u,h.fare_packet (h := f) P.full w,l]


variable [BUP.Law] [ComparisonAPI] [VerticalAPI] [RFAPI]

lemma Sonar.TruePrice.listen_glow {s : Sonar d X} (h : s.TruePrice)
    (v : (axle d X.C).Obj) (z : ℍ) (x : ℚ) :
    Afterglow d (fun n => loft (X.price (fade x n)) d z v)
      ((s.base.sound d z).fare ((s.listen x).obj v)) := by
  have fee w :
      loft (X.price w) d z v =
      ((s.base.loop d z).sound d w).fare
        ((swapDiag _ _ _).obj ((pipe d s.see).obj v)) :=
    (loft_eq (s.base.loop d w) (DMap.shows_one.mpr (h w)) d z v).trans
      (fare_display (s.base.spin d z w) _)
  have edge := (s.base.sound d z).fare_iso (pipe_swap s.see d
    (corner (one d) (pt x)) v)
  rw [show (s.listen x) = pipe d _ from rfl, edge]
  simp_rw [fee]
  exact Drum.glow ..

variable [RoofLaw] [Test.PianoLaw] [Test.TariffLaw] [Test.RFLaw]

lemma Tuner.Reads.listen_glow {t : Tuner X U C} {P : Drum C}
    (h : t.Reads d P) (v : (axle d X.C).Obj) (z : ℍ)
    {a : U.Packet} {x} (m : t.Tuned a x) :
    Afterglow d (fun n => loft (X.price (fade x n)) d z v)
      ((P.sound d z).fare ((pipe d (t.play a)).obj v)) := by
  obtain ⟨p⟩ := h.rod
  have g := (h.truePrice _ p).listen_glow v z x
  rw [Sonar.listen,t.hear] at g
  have E b :
      (P.sound d z).fare ((pipe d (t.play b)).obj v) =
      (P.sound d z).fare ((U.atPacket _ b).obj
        ((swapDiag (axleK d) U.T.bar C).obj ((pipe d t.glance).obj v))) :=
    (P.sound d z).fare_iso (pipe_swap t.glance ..)
  have l := t.tuned p x
  rw [E,edge_fare (P.loop d z) h.rich m.1 l.1 (m.2.trans l.2.symm), ← E]
  exact g

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep

