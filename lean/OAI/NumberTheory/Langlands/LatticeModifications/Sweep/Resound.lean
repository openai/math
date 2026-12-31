module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite.Reverb
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Track
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spindle
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.RankEcho
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Synchronized fare and missed rank
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Lab

lemma same_miss {A B : TriCat.{0}} (P : Price B) {F G : A ⥤ B}
    (h : TriCat.Exact F) (k : TriCat.Exact G)
    (e : ∀ v, P.fare (F.obj v) = P.fare (G.obj v)) (p : ℝ)
    {x y : A} (f : x ⟶ y) :
    miss P p (F.map f) = miss P p (G.map f) := by
  have r (p) v := show P.r p (F.obj v) = P.r p (G.obj v) from congrFun (congrArg Fare.r (e v)) p
  rw [miss,miss,r]
  congr 1
  obtain ⟨_,_,t⟩ := A.cone f
  obtain ⟨_,a,_,u⟩ := P.bounded (G.obj x)
  obtain ⟨n,l⟩ := exists_nat_gt (a-p)
  induction n generalizing p with
  | zero =>
    push_cast at l
    have z := P.r_low (P.low_mono u (by linarith : a ≤ p))
    apply Eq.trans (b := 0)
    · exact le_antisymm ((P.rk_le_source p _).trans ((r p x).trans z).le) (P.rk_nonneg ..)
    · exact le_antisymm (P.rk_nonneg ..) ((P.rk_le_source p _).trans z.le)
  | succ n ih =>
    push_cast at l
    rw [rk_next P p (h t), rk_next P p (k t),r,r,r,ih (p+1) (by linarith)]

lemma row_miss {M : Type} {A : TriCat.{0}} (P : Price A) {x y : Cache.Row M A}
    (i : x ≅ y) (p) (w) : miss P p (x.cash w) = miss P p (y.cash w) :=
  (miss_square _ _ (i.hom.comm w)).symm

namespace Kite
open Probe Cache
variable {M : Type} {X Y : Dial} {d : ℕ}
open Lab
variable [PricingAPI] [RoofLaw] {k : Kite M X Y}

variable [ComparisonAPI] [BUP.Law]
  [Test.PianoLaw] [Test.TariffLaw] [Test.RFLaw]
  [VerticalAPI] [RFAPI]
variable {y : ℚ} {b : k.v.Packet}

lemma Ready.sameSide (h : k.Ready d) (u : k.y.Tuned b y)
    {c} (t : k.y.Tuned c y) (z) (v) :
    (k.drum.sound d z).fare ((pipe d (k.y.play b)).obj v) =
    (k.drum.sound d z).fare ((pipe d (k.y.play c)).obj v) :=
  Afterglow.unique (h.y.listen_glow v z u) (h.y.listen_glow v z t)

lemma Ready.track₁ (h : k.Ready d) (s : k.Sync y b)
    {c} (t : k.y.Tuned c y) (p : k.x.Rod d) (v) :
    Track X (k.drum.shell d)
      ((k.rack.T b).src.h.obj v)
      ((pipe d (k.y.play c)).obj ((k.line p).src.h.obj v)) :=
  fun z => (fare_display (h.x.truePrice _ p z) _).trans
    ((Price.fare_iso (k.drum.sound d z) (Row.srcIso (s.isoLine p v))).trans
       (h.sameSide s.1 t z ((k.line p).src.h.obj v)))

lemma Ready.track₂ (h : k.Ready d) (s : k.Sync y b)
    {c} (t : k.y.Tuned c y) (p : k.x.Rod d) (v) :
    Track X (k.drum.shell d)
      ((k.rack.T b).tgt.h.obj v)
      ((k.fixY p c).obj v) :=
  fun z => (fare_display (h.x.truePrice _ p z) _).trans
    ((Price.fare_iso (k.drum.sound d z) (Row.tgtIso (s.isoLine p v))).trans
       (h.sameSide s.1 t z ((k.line p).tgt.h.obj v)))


lemma Ready.resound (h : k.Ready d) (s : k.Sync y b)
    {c} (t : k.y.Tuned c y) (p : k.x.Rod d) (v) (z l w) :
    miss (X.price z) l ((k.push b w).app v) =
      miss (k.drum.sound d z) l ((pipe d (k.y.play c)).h.map
        (atV ((k.line p).cash w) v)) :=
  (miss_display (h.x.truePrice _ p z) l _).symm.trans
    ((row_miss (k.drum.sound d z) (s.isoLine p v) l w).trans
      (same_miss (A := (axle d Y.C).triCat) (k.drum.sound d z)
        (pipe d (k.y.play b)).exact (pipe d (k.y.play c)).exact (h.sameSide s.1 t z)
        l (atV ((k.line p).cash w) v)))

lemma Ready.same (h : k.Ready d) (s : k.Sync y b)
    {c} (t : k.Sync y c) (v) (z l w) :
    miss (X.price z) l ((k.push b w).app v) =
    miss (X.price z) l ((k.push c w).app v) :=
  let p := h.x.rod.some
  (h.resound s t.1 p v z l w).trans (h.resound t t.1 p v z l w).symm

end Kite
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
