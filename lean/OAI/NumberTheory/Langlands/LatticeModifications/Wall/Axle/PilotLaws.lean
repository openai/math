module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Accuracy

/-!
# Internal pilot transport and radio-comparison interfaces

Used for Axle cost alignment and for Deputy.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open AG Space Shape Scene MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R}

section

variable {F : FieldOver R.toGround} {C : Scene S F}

/-- Cost precision comparison. -/
def Stiff (o : C.Strings) (r s : ℝ) (L : ℕ) : Prop :=
  ∀ (y : C.Framed) {C' : Scene S F} (x : C'.Framed), C'.TagsNear C s →
    x.pilot.badge = y.pilot.badge →
    Agrees (mixed F s L) x.data y.data →
    ∀ {δ}, 0 < δ → δ ≤ s →
    (CrossNear (.const (r * δ)) x.strings o ∨ CrossNear (.const (r * δ)) y.strings o) →
    CrossNear (.const δ) x.strings y.strings

/-- Atlas agreement modulo depth and level. -/
def Sews (y : C.Framed) (s : ℝ) (L : ℕ) {m : ℕ∞} (x : S.atlas m F.ring) : Prop :=
  ∀ z, (S.forget le_top).app z = x → Agrees (mixed F s L) y.data (S.full z)

end

class RadioLaw (S : Shape R) : Prop where
  sharp {F : FieldOver R.toGround} {C : Scene S F}
      (o : C.Strings) (s : ℝ) : ∃ L, Stiff o 1 s L
  coast (b : Badge S R.home) {r : ℝ} (hr : 0 < r) :
    ∃ L, ∀ (F : FieldOver R.toGround) s, Stiff (b.coast.radio F) r s L

class FlightLaw (S : Shape R) : Prop where
  realized {F : FieldOver R.toGround} (C : Scene S F) (p : Pilot S F) :
    ∃ y : C.Framed, y.pilot = p

class CabinLaw (S : Shape R) : Prop where
  exactMatch {F : FieldOver R.toGround} {C : Scene S F}
      (y : C.Framed) (s : ℝ) {L m : ℕ} (high : L ≤ m) :
    Sews y s L ((S.forget (le_top : (m:ℕ∞) ≤ ⊤)).app y.pilot.data)
  simulate {F : FieldOver R.toGround} {C : Scene S F} {s : ℝ} {L m : ℕ}
      [NeZero m] {q : S.inputs F.ring} {a : S.Actor m F.ring}
      {y : C.Framed} {x : S.atlas m F.ring}
      (sews : Sews y s L x)
      (zero : S.inputs.map F.red q = 0)
      (sound : Sound C s L q)
      (ha : a.Fits q) :
    ∃ y' : C.Framed, Sews y' s L (ha.act x) ∧ y'.strings = y.strings ∧
    ∃ (c : S.Actor ⊤ R.home) (hc : c.Fits 0),
      y'.pilot.badge = y.pilot.badge.act c hc ∧
      Actor.lower le_top c = Actor.map F.red a
  restore {F : FieldOver R.toGround} {C : Scene S F}
      (y : C.Framed) {c : S.Actor ⊤ R.home} (hc : c.Fits 0) :
    ∃ y' : C.Framed, y'.pilot.badge = y.pilot.badge.act c hc ∧ y'.strings = y.strings ∧
    ∀ L : ℕ, Actor.lower (m := ↑L) le_top c = 1 →
      ∀ s, Agrees (mixed F s L) y'.data y.data

section
variable {A : Type} [CommRing A] {J : Ideal A} {x y z : S.Matrices A}

lemma Agrees.refl (x : S.Matrices A) : Agrees J x x := rfl

lemma Agrees.symm (h : Agrees J x y) : Agrees J y x := Eq.symm h

lemma Agrees.trans (h : Agrees J x y) (h' : Agrees J y z) : Agrees J x z := Eq.trans h h'

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
