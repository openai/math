module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Cross

/-!
# Panels and lines

There *is* a knot at positive depth (by connectedness). At a knot,
we know generators of the maximal ideal also after extending
constants: simply add the new uniformizer. Thus:

* Two panels of the same label coincide (they pass through the knot,
  cut out by the same equations leaving a principal maximal ideal).
* The slender condition for panels through points is always satisfied.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2

namespace Page

variable [FiberAPI] (A : Page q)

lemma panel_line {g h : Reel q}
    (e : A.panel (whirl g) = A.panel (whirl h)) :
    line A.n g.1 = line A.n h.1 := by
  rw [line_eq_iff,← A.peg_small,← (A.same ..).mp e (A.peg_mem _),A.peg_small]
  exact col_in_line

lemma knot_exists (p : A.n ≠ 0) : ∃ x : A.Point, x.Knot := by
  by_contra! t
  have := A.connected fun x _ _ => (Point.trim (t x)).unique
  exact Point.e₂_out p (by
    have e := A.panel_line (g := Reel.turn) (h := 1) (Subsingleton.elim ..)
    simpa [Reel.turn,act_e₁,e₂] using line_eq_iff.mp e)

variable {A}

namespace Point.Knot

variable {x : A.Point} (k : x.Knot)
include k

lemma bottom : (A.bottom.land x.seat).Knot :=
  Knot.back (x.lands.symm ▸ k) A.bottom_le k.pos

omit k in
lemma base_le : (A.bottom.land x.seat).R ≤ x.R :=
  (mono_land A.bottom_le x.seat).trans (le_of_eq (congrArg Point.R x.lands))

lemma gen (g : Reel q) :
    x.m = x.R * (⌜A.rib g.1⌝ + ⌜A.rib (g.1*turn)⌝ + ⌜A.z⌝) := by
  have h := extend_m A.bottom_le rfl x.seat
  have e : (A.bottom.land x.seat).m =
      (A.bottom.land x.seat).R * (⌜A.rib g.1⌝ + ⌜A.rib (g.1*turn)⌝) :=
    k.bottom.join A.bottom_min g
  rw [x.lands,e] at h
  silk [base_le (x := x),k.rib g.1,k.rib (g.1*turn),x.kit]

lemma pair (g : Reel q) :
    ∃ I, Pocket x.R I ∧ Slender x.R x.m I ∧
      ∀ h : Reel q, line A.n h.1 = line A.n g.1 →
        I ≤ (A.panel (whirl h)).W * ⌜A.z⌝ := by
  have l := x.kit
  have m := k.rib g.1
  refine ⟨x.R * (⌜A.rib g.1⌝ + ⌜A.z⌝), by silk,
    ⟨_,k.rib (g.1*turn),by silk [k.gen g]⟩, fun h e => ?_⟩
  have i := (x.on_panel (whirl h)).mp (k.on _)
  have b := (A.tick (whirl h)).vanishes.mpr ⟨A.peg_mem _,rib_small e⟩
  change A.rib g.1 ∈ _ at b
  silk [(A.tick (whirl h)).ring]

lemma slit (i : A.Panel) : x.Slit i := by
  obtain ⟨g,l⟩ := A.whirling i.sail
  have e := (A.same ..).mpr l
  rw [i.back] at e
  rw [e]
  obtain ⟨_,p,⟨_,m,_⟩,v⟩ := k.pair g
  exact ⟨_,m,by silk [v g rfl]⟩

end Point.Knot

variable (A)

lemma line_panel (g h : Reel q) :
    line A.n g.1 = line A.n h.1 ↔ A.panel (whirl g) = A.panel (whirl h) := by
  refine ⟨fun e => ?_,A.panel_line⟩
  by_cases z : A.n = 0
  · exact (A.tame_panel z).allEq ..
  obtain ⟨x,k⟩ := A.knot_exists z
  obtain ⟨_,p,t,v⟩ := k.pair h
  exact A.fabric.unique ((x.on_panel _).mp (k.on _)) ((x.on_panel _).mp (k.on _))
    p t (v g e) (v h rfl)

lemma smooth : A.fabric.Smooth := by
  intro x i h
  by_cases k : x.Knot
  · exact k.slit i
  exact (Point.trim k).slit h

end Page

lemma knot_seat [FiberAPI] (q : Primes) :
    ∃ r : Seat q, r.OverKnot :=
  let ⟨x,k⟩ := (Page.first q 1).knot_exists one_ne_zero
  ⟨x.seat,_, x.lands.symm ▸ k⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
