module

public import OAI.NumberTheory.Langlands.OCRealization

/-!
# Induction tools for ordinary wires

* Decorate recursively over wires, tracking both the space and bundle.
* Bundle a wire with specific evaluated space and bundle: `Data.Stage`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


universe u

variable {s : Scale} {R : Arith}

abbrev Wire.decorate
    (atom : Space s → R.Bundle)
    (P : Space s → R.Bundle → Sort u)
    (one : P (.unit s) R.unit)
    (pair : ∀ {X Y A B}, P X A → P Y B → P (X.tensor Y) (A.tensor B))
    (leaf : ∀ X, P X (atom X))
    (W : Wire s) : P W.space (W.bundle atom) :=
  Shape.rec
    (motive := fun t => ∀ lab : t.pos → Space s,
      P (space ⟨t, lab⟩) (bundle ⟨t, lab⟩ atom))
    (fun _ => one) (fun lab => leaf (lab ()))
    (fun _ _ l r lab =>
      pair (l fun j => lab (.inl j)) (r fun j => lab (.inr j)))
    W.shape W.lab

namespace Data

inductive Stage (d : Data s R) : Space s → R.Bundle → Type 1 where
  | mk (W : Wire s) : Stage d W.space (d.obj W)

variable {d : Data s R} {F E : LField}
  {X Y Z T : Space s} {A B C D : R.Bundle}

namespace Stage

variable (x : d.Stage X A) (y : d.Stage Y B) (z : d.Stage Z C) (t : d.Stage T D)

abbrev one (d : Data s R) : d.Stage (.unit s) R.unit := mk .one

def pair : d.Stage (X.tensor Y) (A.tensor B) := match x, y with
  | .mk W, .mk V => .mk (.pair W V)

def map : Mat X Y F → Mor A.gen B.gen := match x, y with
  | .mk W, .mk V => d.map W V

variable (h : d.Good F)
include h

lemma congr {M N : Mat X Y F} (hm : M.Admissible)
    (eq : ∀ᶠ i in s.U, M i = N i) :
    x.map y M = x.map y N := by
  cases x; cases y; exact h.congr hm eq

lemma id :
    x.map (F := F) x (.id _) = aid _ := by
  cases x; exact h.id _

lemma add {M N : Mat X Y F} (hm : M.Admissible) (hn : N.Admissible) :
    x.map y (M + N) = x.map y M + x.map y N := by
  cases x; cases y; exact h.add hm hn

lemma seq {M : Mat X Y F} {N : Mat Y Z F} (hm : M.Admissible) (hn : N.Admissible) :
    x.map z (M.seq N) = x.map y M ≫ₐ y.map z N := by
  cases x; cases y; cases z; exact h.seq hm hn

lemma budget {M : Mat X Y F} {m} (hm : M.Budget m) :
    A.Budget B (x.map y M) (d.twist m) := by
  cases x; cases y; exact h.budget hm

lemma tensor {M : Mat X Y F} {N : Mat Z T F} (hm : M.Admissible) (hn : N.Admissible) :
    (x.pair z).map (y.pair t) (M.tensor N) = x.map y M ⊗ₐ z.map t N := by
  cases x; cases y; cases z; cases t; exact h.tensor hm hn

lemma assoc :
    ((x.pair y).pair z).map (F := F) (x.pair (y.pair z)) (.assoc _ _ _) =
      (tAssoc A.gen B.gen C.gen).hom := by
  cases x; cases y; cases z; exact h.assoc _ _ _

lemma braid :
    (x.pair y).map (F := F) (y.pair x) (.braid _ _) = (tBraid A.gen B.gen).hom := by
  cases x; cases y; exact h.braid _ _

lemma lUnit :
    ((one d).pair x).map (F := F) x (.lUnit _) = (tLUnit A.gen).hom := by
  cases x; exact h.lUnit _

lemma rUnit :
    (x.pair (one d)).map (F := F) x (.rUnit _) = (tRUnit A.gen).hom := by
  cases x; exact h.rUnit _

omit h in
lemma incl (h : d.Full) (le : F ≤ E) {M : Mat X Y F} (hm : M.Admissible) :
    x.map y (M.map (LField.incl le)) = x.map y M := by
  cases x; cases y; exact h.incl le hm

end Stage
end Data

end OAI.NumberTheory.Langlands.OC
