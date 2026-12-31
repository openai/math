module

public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Plus
public import OAI.NumberTheory.Langlands.GaloisReciprocity.OnAir

/-!
# Harmony of two broadcasts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Blend Arith Filter
open scoped Ac

variable {L : ℝ} {f : Fixture L} {t : Terrain} {v : Venue f} {D E : Desk t}

/-- Promise kept on moving to a common tape. -/
structure VoiceKept (m : Map v.B.R v.B.R) (b : Broadcast v D)
    {T : ETape v.B.P L} (s : Recital D T) : Prop where
  laws : s.Laws
  widens : b.showAt.Widens s
  eval (p) (x : (D.wheel p).Single) (e : (v.B.P.place p).Eval) (X l h) :
    e.len (Ear s p x X 0 l h) = e.len (m.c (Ear b.showAt p x X 0 l h))

def Recital.chalk {R : Arith} {P : PrimePlaces R} {T : ETape P L}
    (s : Recital D T) (p : t.good) (x : D.F.Single) : Slot.Test t T p :=
  fun X w l h => P.sp p l h _ (s.glyph x X w)

section
variable {T : ETape v.B.P L}
open Slot MeasureTheory

/-- Mixed products; we only record those needed. -/
structure HarmonySide (b : Broadcast v D) (c : Broadcast v E)
    (s : Recital D T) (r : Recital E T) : Prop where
  generic (x : D.F.Single) (y : E.F.Single) (X) :
    rk (s.glyph x X 0 ⊓ r.glyph y X 0) = rk x * rk y * X.val.mass
  binary (x : D.F.Single) (y : E.F.pred (bip Mat.one Mat.one)) (X) :
    rk (s.glyph (D.F.prod x x) X 0 ⊓ r.glyph y X 0) = rk x * rk y * X.val.mass
  wheel (p) (x : (D.wheel p).Single) (y : (E.wheel p).Single) {α β}
      (hx : Local (A := b.T) (p := p.val) (b.showAt.joint p x) α)
      (hy : Local (A := c.T) (p := p.val) (c.showAt.joint p y) β)
      (hy' : Flat (A := c.T) (p := p.val) (c.showAt.joint p y)) (X) {l h} (lh : l ≤ h) :
    (v.B.P.place p).len (s.joint p x X 0 l h ⊓ r.joint p y X 0 l h).obj =
      (∫ e, α e * β e ∂(v.B.P.place p).law) * ((h-l)*X.val.mass)
  switch (p) (x : D.F.Single) (y : (E.wheel p).Single) {α β}
      (hx : Local (A := b.T) (p := p.val) (b.showAt.chalk p x) α)
      (hy : Local (A := c.T) (p := p.val) (c.showAt.joint p y) β)
      (hy' : Flat (A := c.T) (p := p.val) (c.showAt.joint p y)) (X) {l h} (lh : l ≤ h) :
    (v.B.P.place p).len (s.chalk p x X 0 l h ⊓ r.joint p y X 0 l h).obj =
      (∫ e, α e * β e ∂(v.B.P.place p).law) * ((h-l)*X.val.mass)

end

structure Harmony (m : Map v.B.R v.B.R) (b : Broadcast v D) (c : Broadcast v E) where
  T : ETape v.B.P L
  left : Recital D T
  right : Recital E T
  valid : T.Valid
  unit : T.mult = 1
  kept_left : VoiceKept m b left
  kept_right : VoiceKept m c right
  side : HarmonySide b c left right
  flip : HarmonySide c b right left

/-- Foreign horizontal glyphs as cylinders. -/
structure Mask (v : Venue f) (D : Desk t) where
  T : ETape v.B.P L
  K : v.B.R.Bundle
  s : Recital D (T.amplify K)
  valid : T.Valid
  unit : T.mult = 1
  neutral : K.Neutral
  rank : K.rank = 1
  valid_amp : (T.amplify K).Valid
  laws : s.Laws
  horizontal (x : D.H.Single) :
    ∃ z : K.Cut, K.Clear z ∧ ∀ X w,
      s.glyph (D.hf x) X w = (tRight (T.S X w).gen).sub z

structure Harmonics (v : Venue f) (t : Terrain) where
  m : Map v.B.R v.B.R
  places (p) : m.place (v.B.P.place p) = v.B.P.place p
  strong : m.Strong
  harmony {D E : Desk t} (b : Broadcast v D) (c : Broadcast v E) :
    D.Spokes → E.Spokes → Nonempty (Harmony m b c)
  mask {D : Desk t} (b : Broadcast v D) : D.Spokes → Nonempty (Mask v D)

class HarmonicsAPI : Prop where
  exists_harmonics {L : ℝ} {f : Fixture L} (v : Venue f) (t : Terrain)
      (wide : 2 * t.L ≤ L) : Nonempty (Harmonics v t)

namespace Harmony
variable {m : Map v.B.R v.B.R} {b : Broadcast v D} {c : Broadcast v E}
  (h : Harmony m b c)

def symm : Harmony m c b :=
  ⟨h.T, h.right, h.left, h.valid, h.unit, h.kept_right, h.kept_left, h.flip, h.side⟩

def solo : Broadcast v D :=
  ⟨h.T, h.left, h.valid, h.unit, h.kept_left.laws⟩

end Harmony

def Broadcast.Widens (b c : Broadcast v D) : Prop :=
  b.showAt.Widens c.showAt

lemma Broadcast.Widens.plays {s : League f t} {D : s.campus.Kiosk}
    {b c : Broadcast v D.toDesk} (h : b.Widens c) (hb : b.Plays D) :
    c.Plays D :=
  fun {_ _ _} h₀ => h (hb h₀)

lemma Harmony.widens {m : Map v.B.R v.B.R} {b : Broadcast v D} {c : Broadcast v E}
    (h : Harmony m b c) : b.Widens h.solo :=
  h.kept_left.widens

namespace Harmonics
variable (k : Harmonics v t)

def move (b : Broadcast v D) : Broadcast v D where
  T := b.T.map k.m v.B.P
  showAt := b.showAt.moved k.places k.strong b.valid
  valid := Flow.valid_move k.places k.strong b.valid
  unit := b.unit
  laws := b.laws.moved k.places k.strong b.valid

lemma widens (b : Broadcast v D) : b.Widens (k.move b) :=
  b.showAt.widens_moved k.places k.strong b.valid

lemma shift (b : Broadcast v D) (d : ℝ) :
    ∃ b' : Broadcast v D, b.Widens b' ∧
      ∀ (p) (x : (D.wheel p).Single) (e : (v.B.P.place p).Eval) (X l h),
        e.len (Ear (k.move b').showAt p x X 0 l h) =
          Real.exp d * e.len (Ear (k.move b).showAt p x (sunset d X) 0 l h) := by
  have hd := (Real.exp_pos d).le
  obtain ⟨t⟩ := trip b.laws b.valid d (b.valid.neutral hd)
    (by rw [b.valid.rank hd, b.unit, one_mul])
  exact ⟨⟨t.tape,t.run,t.valid,t.mass.trans b.unit,t.laws⟩, t.widens,
    t.eval k.places k.strong b.valid⟩

lemma eval {b : Broadcast v D} {c : Broadcast v E} (h : Harmony k.m b c)
    (p) (x : (D.wheel p).Single) (e : (v.B.P.place p).Eval) (X l h') :
    e.len (Ear h.left p x X 0 l h') = e.len (Ear (k.move b).showAt p x X 0 l h') :=
  (h.kept_left.eval ..).trans (iso_eval e (ear_moved k.places k.strong b.valid
    b.showAt p x X 0 l h'))

end Harmonics

end OAI.NumberTheory.Langlands.GaloisReciprocity
