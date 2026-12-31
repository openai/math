module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterDial
public import OAI.NumberTheory.Langlands.LatticeModifications.Payload

/-!
# Inscription of a diagonal of payloads on a matrix

With years, words, flexible chart dials. For coins use `Ink`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

namespace Dial

variable {I J : Type} {M : Machine I} {i : I}
variable {p q : Pkt (M.N i) Grade}
variable {A B : J → Tokens} {X Y : J → M.N i}
variable (a : Dial M i p A X) (b : Dial M i q B Y)

/-- A charted payload on each diagonal. -/
structure Writes {D : J → Tokens}
    (f : ∀ j, (M.bench i).Arr (X j) (M.V i (D j) ⊗ₒ Y j))
    (g : Mat (M.R i) (M.bench i).A p q) : Prop where
  diag j : (a.pos j).Writes (b.pos j) (h := deg (D j)) (f j) (g.at (a.idx j) (b.idx j))
  off {j k} : j ≠ k → g.at (a.idx j) (b.idx k) = 0

/-- Coin chart. -/
def Ink (b : Dial M i q B X) {D : J → Tokens}
    (f : ∀ j, EntryCoin M i (D j))
    (g : Mat (M.R i) (M.bench i).A p q) :=
  a.Writes b (fun j => Payload.carry (M.bench i).A (f j) (X j)) g

variable {D : J → Tokens} (f : ∀ j, (M.bench i).Arr (X j) (M.V i (D j) ⊗ₒ Y j))
variable (h : ∀ j, deg (A j) + deg (D j) = deg (B j))

def write : Mat (M.R i) (M.bench i).A p q :=
  Equiv.piCongrLeft (fun s => ∀ t, Ent _ _ (p.term s) (q.term t)) a.idx fun j =>
    onlyAt (b.idx j)
      (Posture.write (M.R i) (M.bench i).A (a.pos j) (b.pos j) (f j) (h j))

theorem writes_write : a.Writes b f (a.write b f h) := by
  constructor
  · intro j; exact ⟨_,by erw [write, Mat.at, Equiv.piCongrLeft_apply_apply, onlyAt, dite_eq_left rfl]⟩
  · intro j k ne; erw [write, Mat.at, Equiv.piCongrLeft_apply_apply, onlyAt,
      dite_eq_right (b.idx.injective.ne ne)]

def paint (b : Dial M i q B X) (v : ∀ j, EntryCoin M i (D j))
    (h : ∀ j, deg (A j) + deg (D j) = deg (B j)) :
    Mat (M.R i) (M.bench i).A p q :=
  a.write b (fun j => Payload.carry (M.bench i).A (v j) (X j)) h

theorem ink_paint (b : Dial M i q B X) (v : ∀ j, EntryCoin M i (D j))
    (h : ∀ j, deg (A j) + deg (D j) = deg (B j)) :
    a.Ink b v (paint a b v h) :=
  writes_write ..

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
