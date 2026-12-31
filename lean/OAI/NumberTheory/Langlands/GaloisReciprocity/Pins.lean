module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Recital
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Fusion
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Campus.Climate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation

/-!
# Physical independence test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet

variable {t : Terrain} {W : Campus t} {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- Event built by unary lattice operations from pitched readings. -/
inductive Desk.IsEvent (D : Desk t) (p : t.good) : (D.wheel p).Single → Prop
  | read (i x) : IsEvent D p (D.read p i x)
  | bot : IsEvent D p ⊥
  | top : IsEvent D p ⊤
  | sup {x y} : IsEvent D p x → IsEvent D p y → IsEvent D p (x ⊔ y)
  | inf {x y} : IsEvent D p x → IsEvent D p y → IsEvent D p (x ⊓ y)

namespace Campus

/-- Synchrony hypothesis in fusions. -/
def Syncs (D : W.Kiosk) (p : t.good) (x : (D.wheel p).Single) : Prop :=
  ∀ (E : W.Kiosk) (l r : D.Push E),
    Desk.Fusion l r → Saves D E l → Saves D E r → l.w p x = r.w p x

/-- Any synchronizing event is physically constant, evaluation by evaluation. -/
def Pins (D : W.Kiosk) {T : ETape P L} (s : Recital D.toDesk T) : Prop :=
  ∀ (p : t.good) (x : (D.wheel p).Single), D.IsEvent p x → Syncs D p x →
    ∀ e : (P.place p).Eval, ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
      ∀ (B : t.Frame L) (w l h : ℝ), l ≤ h →
        e.len (s.joint p x B w l h).obj = b * ((h-l) * (T.mult * B.val.mass))

end Campus

end OAI.NumberTheory.Langlands.GaloisReciprocity
