module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Pattern.ProfileLevel

/-!
# Untwisted, negative and full twist modes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

inductive Mode
  | bare
  | loss
  | all
deriving DecidableEq

instance : PartialOrder Mode where
  le a b := (b = .bare → a = .bare) ∧ (a = .all → b = .all)
  le_refl _ := ⟨id,id⟩
  le_trans _ _ _ h k := ⟨fun e => h.1 (k.1 e), fun e => k.2 (h.2 e)⟩
  le_antisymm a b := by cases a <;> cases b <;> simp

theorem Mode.le_all (a : Mode) : a ≤ .all := ⟨by simp, by simp⟩
theorem Mode.bare_le (a : Mode) : .bare ≤ a := ⟨by simp, by simp⟩
theorem Mode.le_loss {a : Mode} (h : a ≠ .all) : a ≤ .loss :=
  ⟨by simp, fun e => (h e).elim⟩

variable {B : Base} {T : Tower B} {J : Type}

/-- The diagonal patterns available as twists. -/
@[ext]
structure Label (y : J) (L : T.Level) (m : Mode) where
  pat : Pattern T y
  at_level : pat.At L
  bare : m = .bare → pat = 0
  negative : m ≠ .all → pat ≤ 0

namespace Label

variable {y : J} {L : T.Level} {m : Mode}

instance : Zero (Label y L m) :=
  ⟨⟨0, Pattern.at_zero, fun _ => rfl, fun _ => le_rfl⟩⟩

instance : Add (Label y L m) := ⟨fun p q =>
  ⟨_, p.at_level.add q.at_level, fun h => by rw [p.bare h, q.bare h, add_zero],
    fun h => add_nonpos (p.negative h) (q.negative h)⟩⟩


instance : Max (Label y L m) := ⟨fun p q =>
  ⟨_, p.at_level.sup q.at_level, fun h => by rw [p.bare h, q.bare h, sup_idem],
    fun h => sup_le (p.negative h) (q.negative h)⟩⟩

instance : Min (Label y L m) := ⟨fun p q =>
  ⟨_, p.at_level.inf q.at_level, fun h => by rw [p.bare h, q.bare h, inf_idem],
    fun h => le_trans inf_le_left (p.negative h)⟩⟩

def all (p : Pattern T y) (h : p.At L) : Label y L .all := ⟨p,h,by simp,by simp⟩

def loss (p : Pattern T y) (h : p.At L) (hp : p ≤ 0) : Label y L .loss :=
  ⟨p,h,by simp,fun _ => hp⟩

instance : SMul ℝ (Label y L .all) :=
  ⟨fun r p => all _ (p.at_level.smul r)⟩

@[simp] theorem zero_pat : (0 : Label y L m).pat = 0 := rfl

variable (p q : Label y L m)

@[simp] theorem add_pat : (p+q).pat = p.pat + q.pat := rfl
@[simp] theorem sup_pat : (p ⊔ q).pat = p.pat ⊔ q.pat := rfl
@[simp] theorem inf_pat : (p ⊓ q).pat = p.pat ⊓ q.pat := rfl

instance : AddCommMonoid (Label y L m) where
  nsmul := nsmulRec
  add_assoc _ _ _ := Label.ext (add_assoc ..)
  add_zero _ := Label.ext (add_zero _)
  zero_add _ := Label.ext (zero_add _)
  add_comm _ _ := Label.ext (add_comm ..)

end Label
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
