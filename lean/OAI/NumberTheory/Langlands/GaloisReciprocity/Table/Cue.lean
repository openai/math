module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Song

/-!
# Finite tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open _root_.Topology
open Filter hiding map_top map_bot map_inf map_sup

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

/-- A lattice test on two colors. -/
inductive Cue (A : Type)
| a (B : Set A)
| b (B : Set A)
| bot
| top
| sup (u v : Cue A)
| inf (u v : Cue A)

namespace Cue

variable {L M A : Type} [Lattice L] [BoundedOrder L]
  [Lattice M] [BoundedOrder M]

def eval (x y : Set A → L) : Cue A → L
  | a c => x c
  | b c => y c
  | bot => ⊥
  | top => ⊤
  | sup u v => u.eval x y ⊔ v.eval x y
  | inf u v => u.eval x y ⊓ v.eval x y

lemma map (f : BoundedLatticeHom L M) {x y : Set A → L} {u v : Set A → M}
    (hx : ∀ c, f (x c) = u c) (hy : ∀ c, f (y c) = v c)
    (t : Cue A) : f (t.eval x y) = t.eval u v := by
  induction t <;> simp_all [eval]

end Cue

inductive Check (A : Type)
| bot
| top
| sup (b c : Set A)
| inf (b c : Set A)
| split (b c : Set A)
| meet (d e : A)
deriving Fintype

namespace Check

variable {A : Type}

instance [Finite A] : Finite (Check A) := by
  let := Fintype.ofFinite A
  infer_instance

def left : Check A → Cue A
  | bot => .a ⊥
  | top => .a ⊤
  | sup b c => .a (b ⊔ c)
  | inf b c => .a (b ⊓ c)
  | split b c => .sup (.inf (.b c) (.a b)) (.inf (.b c) (.a bᶜ))
  | meet d e => .inf (.a {d}) (.b {e})

def right : Check A → Cue A
  | bot => .bot
  | top => .top
  | sup b c => .sup (.a b) (.a c)
  | inf b c => .inf (.a b) (.a c)
  | split _ c => .b c
  | meet _ _ => .bot

end Check

/-- A check is requested unless testing a pair allowed by the table. -/
def Song.request (s : Song Q) (p : t.good) (j : ℤ) : Check s.A → Prop
  | .meet d e => Q.c p j ≠ s.k d e
  | _ => True

namespace Label

variable {L A : Type} [Lattice L] [BoundedOrder L]

lemma decode (x : Set A → L) {M : Type} [Lattice M] [BoundedOrder M]
    (f : BoundedLatticeHom L M) (hf : Function.Injective f)
    (u v : Set A → M) (hu : ∀ b, f (x b) = u b)
    (eqn : ∀ c : Check A, (∀ d e, c ≠ .meet d e) → c.left.eval u v = c.right.eval u v) :
    ∃ l : Label L A, ∀ b, l.cell b = x b := by
  refine ⟨⟨{ toFun := x, map_top' := ?_, map_bot' := ?_, map_sup' := ?_, map_inf' := ?_ }⟩,
    fun _ => rfl⟩
  · intro a b
    apply hf; rw [map_sup,hu,hu,hu]
    exact eqn (.sup a b) (by simp)
  · intro a b
    apply hf; rw [map_inf,hu,hu,hu]
    exact eqn (.inf a b) (by simp)
  · apply hf; rw [map_top,hu]; exact eqn .top (by simp)
  · apply hf; rw [map_bot,hu]; exact eqn .bot (by simp)

lemma patches (x y : Label L A) {P : Check A → Prop}
    (comm : x.Comm y) (h : ∀ d e, P (.meet d e) → x.atom d ⊓ y.atom e = ⊥)
    (c : Check A) (ok : P c) :
    c.left.eval x.cell y.cell = c.right.eval x.cell y.cell := by
  cases c with
  | bot => exact map_bot x.cell
  | top => exact map_top x.cell
  | sup b c => exact map_sup x.cell b c
  | inf b c => exact map_inf x.cell b c
  | split b c => exact comm c b
  | meet d e => exact h d e ok

end Label

lemma Song.wants (s : Song Q) (p j) (c : Check s.A) (ne : ∀ d e, c ≠ .meet d e) :
    s.request p j c := by
  cases c with
  | meet d e => exact False.elim (ne d e rfl)
  | _ => trivial

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
