module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RevWire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-!
# Re-reading claims after a book revision
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac Classical

variable {I : Type} {M : Machine I} {R : M.Revision} {i : I}

/-- Read the later plate at earlier books. -/
def Plate.retake {p : Lamps M} (u : Plate (M := M.revise R) p) : Plate p :=
  fun i A => if h : (M.revise R).V i A = M.V i A then h ▸ u.cut i A else ⊥

def Plate.Alike {p : Lamps M} (u : Plate p) (t : Plate (M := M.revise R) p) (s : Station I)
    (x : Qty) :=
  OrdLE s x u (t.retake (M := M)) ∧ OrdLE s x (t.retake (M := M)) u

def Slip.revise (r : Slip M i) (R : M.Revision) : Slip (M.revise R) i where
  root := r.root
  rest := r.rest
  fee := if e : M.V i r.rest = (M.revise R).V i r.rest then Eq.rec (motive := fun X _ => Coin (M.bench i) X) r.fee e else 0

def Receipts.revise {p} (r : Receipts M p) (R : M.Revision) : Receipts (M.revise R) p :=
  fun i j => (r i j).revise R

structure Reprint (M : Machine I) (R : M.Revision) (i : I) (B : Tokens) : Prop where
  covers : (M.R i).Covers (R i) B

namespace Reprint

variable {B : Tokens} (h : Reprint M R i B)
include h

lemma V {A : Tokens} (a : A ⊆ B) : M.V i A = (M.revise R).V i A :=
  h.covers.obj (.deg a)

omit h in
private lemma coin {b : Bench} {X Y : b.N} (e : X = Y) (g : Coin b X) (p : Prop) :
    let f : Coin b Y := e ▸ g
    ArrowEq g f ∧ (Turned g ∨ (p ∧ g.IsIso) → Turned f ∨ (p ∧ f.IsIso)) := by
  cases e
  exact ⟨.rfl,id⟩

lemma fee (r : Slip M i) (u : r.rest ⊆ B) :
    ArrowEq r.fee (r.revise R).fee ∧
      (Mint M i r.rest r.fee → Mint (M.revise R) i r.rest (r.revise R).fee) := by
  simp only [Slip.revise, dite_eq_left (h.V u)]
  exact coin (h.V u) r.fee _

variable {X : Tokens}

lemma valid {r : Slip M i} (v : r.Valid X) (u : X ⊆ B) :
    (r.revise R).Valid X :=
  ⟨v.principal, v.rest, (h.fee r
    (v.rest ▸ Finset.sdiff_subset.trans u)).2 v.mint⟩

lemma book_mul {A C : Tokens} (d : CatWords A C X) (u : X ⊆ B) :
    ArrowEq ((M.book i).mul A C X) (((M.revise R).book i).mul A C X) := by
  simp only [Machine.book,Graded.book,dite_eq_left d.add]
  exact h.covers.mul d.add (.deg (d.left.trans u)) (.deg (d.right.trans u))

omit h in
private lemma put_eq {b : Bench} {A C X A' C' X' : b.N}
    (a : A = A') (c : C = C') (x : X = X')
    {g : Coin b C} {g' : Coin b C'}
    {m : Mor (A ⊗ₒ C) X} {m' : Mor (A' ⊗ₒ C') X'}
    (e : ArrowEq g g') (s : ArrowEq m m') :
    ArrowEq (b.F.map (tRUnit A).inv ≫ₐ b.A.wl _ g ≫ₐ b.F.map m)
      (b.F.map (tRUnit A').inv ≫ₐ b.A.wl _ g' ≫ₐ b.F.map m') := by
  subst A' C' X'
  rw [e.eq,s.eq]
  exact .rfl

lemma slip_map {r : Slip M i} (v : r.Valid X) (u : X ⊆ B) :
    ArrowEq (r.map X) ((r.revise R).map X) := by
  have d : CatWords r.root r.rest X := v.rest ▸ CatWords.symm
    ⟨Finset.sdiff_disjoint, Finset.sdiff_union_of_subset v.principal.subset⟩
  exact put_eq (h.V (d.left.trans u)) (h.V (d.right.trans u)) (h.V u)
    (h.fee r (d.right.trans u)).1 (h.book_mul d u)

variable {p : Lamps M} (P : Plate (M := M.revise R) p)

lemma cut (u : X ⊆ B) : (P.retake (M := M)).cut i X ≍ P.cut i X := by
  simp only [Plate.retake,Plate.cut,dite_eq_left (h.V u).symm]
  exact eqRec_heq _ _

omit h in
private lemma push {C : Ac} [Abel C] {A A' Y Y' : C}
    {f : Mor A Y} {f' : Mor A' Y'} (e : ArrowEq f f')
    {s : Sb A} {s' : Sb A'} (k : s ≍ s') :
    f.push s ≍ f'.push s' := by
  cases e
  cases eq_of_heq k
  rfl

lemma signed {r : Slip M i} (v : r.Valid X) (u : X ⊆ B) :
    (P.retake (M := M)).signed i X r ≍ P.signed i X (r.revise R) :=
  push ((h.slip_map v u).map (p i).eye.view) (h.cut P (v.principal.subset.trans u))

variable {t : Atom (M.N i) Grade}

omit h in
lemma housed_word (u : Housed B t.g) : word t ⊆ B := by
  simp only [word,undeg]
  split
  case isTrue h =>
    intro x v
    by_contra b
    have := u x b
    rw [← h.choose_spec] at this
    simp [deg,v] at this
  exact Finset.empty_subset _

omit h in
private lemma orientation {N : Ac.{0}} [Tensor N] {X Y X' Y' : N}
    (x : X = X') (y : Y = Y') (A : N)
    {p : Prop} (e : p → X = Y) (e' : p → X' = Y') :
    ArrowEq ((tBraid _ _).hom ≫ₐ
      if h : p then A ◁ₐ (show Mor X Y from (e h) ▸ aid X) else 0)
      ((tBraid _ _).hom ≫ₐ
      if h : p then A ◁ₐ (show Mor X' Y' from (e' h) ▸ aid X') else 0) := by
  subst X' Y'
  exact .rfl

lemma orient (u : Housed B t.g) :
    ArrowEq (M.orient i t) ((M.revise R).orient i t) :=
  orientation (h.V (housed_word u)) (h.covers.obj u) t.aux
    (p := deg (word t) = t.g) (congrArg (M.R i).v) (congrArg (R i).v)

omit h in
private lemma wr {b : Bench} {p : Lamp b} {X X' : b.N} (e : X = X')
    {s : p.Cut X} {s' : p.Cut X'} (w : s ≍ s') (A) :
    p.wr s A ≍ p.wr s' A := by
  subst X'
  cases eq_of_heq w
  rfl

lemma atom (u : Housed B t.g) {r : Slip M i} (v : r.Valid (word t)) :
    (P.retake (M := M)).atom i t r ≍ P.atom i t (r.revise R) :=
  push ((h.orient u).map _) (wr (h.V (housed_word u)) (h.signed P v (housed_word u)) _)

variable {a : Pkt (M.N i) Grade}

omit h in
private lemma sup {C : Ac} [Abel C] {J : Type} [Fintype J] {X X' : C}
    (e : X = X') {f : J → Sb X} {g : J → Sb X'} (w : ∀ j, f j ≍ g j) :
    Finset.univ.sup f ≍ Finset.univ.sup g := by
  subst X'
  cases funext (fun j => eq_of_heq (w j))
  rfl

lemma packet (u : a.Housed B) {r : a.idx → Slip M i}
    (v : ∀ j, (r j).Valid (word (a.term j))) :
    (P.retake (M := M)).packet i a r ≍ P.packet i a (fun j => (r j).revise R) :=
  sup (congrArg (p i).eval (Machine.same_wire h.covers u))
    (fun j => push ((Machine.same_into h.covers u j).map _) (h.atom P (u j) (v j)))

end Reprint

variable {U : UFrame I} {p : Lamps M} {a : Batch M.N} {r : Receipts M a}

/-- Valid receipts copy to the later book on any housed packet.
Every corresponding pair of claims agrees literally. -/
lemma Receipts.Valid.revise (v : r.Valid U) (R : M.Revision)
    (h : ∀ᶠ i in U.f, ∃ B, Reprint M R i B ∧ (a i).Housed B) :
    (r.revise R).Valid U ∧
    ∀ᶠ i in U.f, ∀ (p : Lamps M) (P : Plate (M := M.revise R) p),
      (P.retake (M := M)).claim r i ≍ P.claim (r.revise R) i := by
  constructor
  · filter_upwards [v,h] with i vi hi
    obtain ⟨_,w,x⟩ := hi
    exact fun j => w.valid (vi j) (Reprint.housed_word (x j))
  filter_upwards [v,h] with i vi hi
  obtain ⟨_,w,x⟩ := hi
  exact fun _ P => w.packet P x vi

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
