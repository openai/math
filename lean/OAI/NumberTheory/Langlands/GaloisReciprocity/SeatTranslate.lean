module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Frames
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Spools
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat

/-!
Window translation in the seat and spools.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections Arith

variable {R : Arith} {K : Sky} (k : Seat R K) {a b c d : ℝ}

namespace Seat

def moveWindow (C : R.Bundle) (w p) (h : width a b = width c d) :
    k.Acut C w p a b ≃o k.Acut C w p c d :=
  ((k.P.place p).translate h _).dual

lemma Station.move_sp {k : Seat R K} {p} (hp : k.Station p)
    (C w) (h : width a b = width c d) (x) :
    k.moveWindow C w p h (k.sp C w p a b x) = k.sp C w p c d x := by
  have := hp.places.spec (mem_singleton p)
  exact congrArg OrderDual.toDual ((k.P.spec p).translate_sp h _ _)

lemma move_elength (C w p) (h : width a b = width c d) (e : k.P.Eval p) (x) :
    e.elength (k.moveWindow C w p h x) = e.elength x := by
  rw [e.elength_eq_gap,e.elength_eq_gap]
  have a := e.gap_translate h ⊤ x.ofDual
  rw [OrderIso.map_top] at a
  exact a

end Seat

lemma flip_width (h : width a b = width c d) :
    width (-b) (-a) = width (-d) (-c) := by
  simpa only [width, neg_sub_neg] using h

variable {k} {S : Static} {E : Base} {M : MountOp S R} {Q : Spools k M E}

theorem Spools.Valid.wet_move (hQ : Q.Valid) (A) {w} (hw : 0 ≤ w)
    (p) (h : width a b = width c d) (x) :
    Q.wet A w p c d (k.moveWindow (M.r.tile A) w p (flip_width h) x) =
      (E.prime p).translate h _ (Q.wet A w p a b x) := by
  obtain ⟨z,hz⟩ := (k.P.place p).reduce_surjective _ _ _ x.ofDual
  have e : x = OrderDual.toDual ((k.P.reduce p (-b) (-a)).sub z) :=
    congrArg OrderDual.toDual hz.symm
  obtain ⟨y,h₁,h₂⟩ := hQ.wet_same A hw p h z
  have f : k.moveWindow (M.r.tile A) w p (flip_width h) x =
      OrderDual.toDual ((k.P.reduce p (-d) (-c)).sub z) := by
    rw [e]
    exact congrArg OrderDual.toDual ((k.P.place p).translate_sub _ z)
  rw [f,h₂,e,h₁]
  exact ((E.prime p).translate_sub h y).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity
