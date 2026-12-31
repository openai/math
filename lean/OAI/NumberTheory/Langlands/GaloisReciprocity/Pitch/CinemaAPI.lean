module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Title
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Forecast
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exposure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Clings
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Pitch aperture payload

* `Print`: arithmetic realization of all cuts of a skyview scene.
* `TitlePeel`: peeling comparisons for weather.
* `CinemaAPI`: theorem interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections OrderDual
open scoped Ac

variable {R : Arith} {g : Geo} {k : Seat R g.K} {M : MountOp g.S R}

namespace Aperture

variable {b : Box} (v : Aperture g b) (D : LowDeck k M g.F)

/-- Arithmetic realization on a window. -/
structure Print (w : Window) (u : ℝ) where
  send {A : Alphabet} : v.scene.Cut A → k.Acut (M.r.tile A) u w.p (-w.b) (-w.a)
  send_bot {A} : send (⊥ : v.scene.Cut A) = ⊥
  send_top {A} : send (⊤ : v.scene.Cut A) =
    k.aper (M.r.tile A) u w.p (-w.b) (-w.a) (g.box .low b).thick
  send_inf {A} (x y : v.scene.Cut A) : send (x ⊓ y) = send x ⊓ send y
  send_sup {A} (x y : v.scene.Cut A) : send (x ⊔ y) = send x ⊔ send y
  rk_send {A} (x : v.scene.Cut A) :
    rk (send x) = w.len * (g.box .low b).thick.mass * rk x
  send_beam {A} (x : (g.scene (g.box .low b)).Cut A) :
    send (v.beam.cut x) =
      k.sp (M.r.tile A) u w.p (-w.b) (-w.a) (D.read x u)
  send_paint {A} (x : Ray g → g.S.Cut A) :
    send (v.scene.paint (x ∘ v.ray)) =
      title g k M u w.p (-w.b) (-w.a) b.band (g.box .low b).thick x
  send_gate {A B : Alphabet} (f : A.Gate B) (x : v.scene.Cut A) :
    send (v.scene.push f.port x) =
      toDual (((k.P.reduce w.p (-w.b) (-w.a)).map
        ((k.t.T u).obj ◁ₐ (M.r.iso f).hom)).push (send x).ofDual)

end Aperture

/-- The skyview plays in each aperture, at any broad width. -/
def Skyview.Views (κ : Skyview g) (D : LowDeck k M g.F) : Prop :=
  ∀ (w : Window), g.K.good w.p →
    ∀ b {u}, (g.box .low b).thick.mass < u →
      Nonempty ((κ w b).Print D w u)

variable (g) (D : LowDeck k M g.F)

/-- Aperture beam read of a surface-board cut, on the low side
and at an arbitrary slot profile. -/
def clipBoard (w : ℝ) (p : Nat.Primes) (a b : ℝ) (F : Profile g.K.G)
    {A} (x : g.F.board.Cut A) : k.Acut (M.r.tile A) w p a b :=
  k.sp (M.r.tile A) w p a b (D.read ((g.F.reduce ⟨.low, F⟩).cut x) w)

/-- Peeling comparison for specialized reads versus title.
Slot F+G at **one** broad width w; peel off F, comparing to G.
First inequality: peeled meet. Second inequality: peeled join. -/
def TitlePeel : Prop :=
  ∀ {p}, g.K.good p →
  ∀ {d F G}, Watches g.K p d F → Watches g.K p d G →
  ∀ {w}, (F + G).mass < w →
  ∀ (a b : ℝ) {A} (x : g.F.board.Cut A) (z : Ray g → g.S.Cut A),
    let V := k.aper (M.r.tile A) w p a b F
    let y := fun H => clipBoard g D w p a b H x
    let t := fun H => title g k M w p a b d H z
    rk ((V ⊔ y (F + G)) ⊓ (V ⊔ t (F + G))) ≤ rk V + rk (y G ⊓ t G) ∧
    rk (V ⊔ (y (F + G) ⊔ t (F + G))) ≤ rk V + rk (y G ⊔ t G)

open Arith

class CinemaAPI : Prop where
  cinema
      {R : Arith} [Ambient R] [Full R] [Trimmed R] (g : Geo)
      {k : Seat R g.K} {M : MountOp g.S R} {P : k.Peeler} {D : LowDeck k M g.F}
      (span : g.C.FiniteSpan)
      (hk : k.Valid) (hm : M.Valid) (hp : P.Valid) (hs : g.F.SlotLaw)
      (hd : D.Good) (hc : D.Clings P) :
    HasTitles g k M ∧ TitlePeel g D ∧
    (∃ κ : Skyview g, κ.Sound ∧ κ.Views D) ∧
    (D.Exposed → g.Nesting)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
