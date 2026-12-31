module

public import OAI.NumberTheory.Langlands.LatticeModifications.Book.BookImage
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Books of token words

Applying the signed sections/dust framework to the syntax of tokens.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N : Ac.{0}} [Tensor N]

open Dust

/-- Same column decorations on a dictionary.
Doesn't address rotor arrows. -/
structure Dust.Weave.Same {α : Type} [DecidableEq α]
    (F : Finset α) (w w' : Weave N α) : Prop where
  base : Book.Agrees F w.b w'.b
  carrier : Book.Agrees F.powerset w.r.book w'.r.book
  inc {c : Cell α} : c.Fits F → ArrowEq (w.inc c) (w'.inc c)
  retract {c : Cell α} : c.Fits F → ArrowEq (w.retract c) (w'.retract c)

namespace Supply.Tray

open Dust

variable {A B C : Tokens} {T T' : Tray}

theorem Names.takes_base (n : T.Names) : Book.Takes T.kit.tokens T.badges T.base where
  sub := n.base_sub
  cat p _ := ⟨base_disjoint T p.disj, by rw [← p.eq, base_union]⟩

theorem Names.takes_dust (n : T.Names) :
    Book.Takes T.kit.tokens T.badges.powerset T.dust where
  sub := n.dust_sub
  cat p s := ⟨n.dust_disjoint (p.left.trans s) p.disj, by rw [← p.eq, dust_union]⟩

/-- Cell of a token word. -/
def cell (T : Tray) (A : Tokens) : Cell Badge :=
  ⟨T.base A, T.dust A⟩

theorem Names.fits (n : T.Names) (a : A ⊆ T.kit.tokens) : (T.cell A).Fits T.badges :=
  ⟨n.base_sub a, n.dust_sub a, fun h => apart h A⟩

theorem Names.join (n : T.Names) (p : CatWords A B C) (s : C ⊆ T.kit.tokens) :
    Join (T.cell A) (T.cell B) (T.cell C) :=
  ⟨n.takes_base.cat p s, n.takes_dust.cat p s⟩

theorem cell_eq (n : T'.Names) (s : T ⊆ T') (a : A ⊆ T.kit.tokens) :
    T.cell A = T'.cell A := by simp only [cell, base_eq n s a, dust_eq n s a]

def colBook (T : Tray) (b : Book N Badge) (r : Book N Badges) : Book N Token :=
  ((b.pull T.base T.base_empty).tensor (r.pull T.dust T.dust_empty)).copies T.dust

theorem colBook_agrees (n : T'.Names) (s : T ⊆ T') {b b' : Book N Badge} {r r' : Book N Badges}
    (h : Book.Agrees T.badges b b') (k : Book.Agrees T.badges.powerset r r') :
    Book.Agrees T.kit.tokens (T.colBook b r) (T'.colBook b' r') :=
  let m := n.mono s
  ((h.pull m.takes_base (fun _ => base_eq n s)).tensor
    (k.pull m.takes_dust (fun _ => dust_eq n s))).copies (fun _ => dust_eq n s)

/-- Book of token words, using signed sections of their cells. -/
def weaveBook (T : Tray) (w : Weave N Badge) : Book N Token where
  v A := w.v (T.cell A)
  unit := (T.colBook w.b w.r.book).unit ≫ₐ w.retract (T.cell ∅)
  mul A B C := w.mult (T.cell A) (T.cell B) (T.cell C)

variable {w w' : Weave N Badge}

set_option backward.isDefEq.respectTransparency.types false in
theorem inc_isHom (n : T.Names) (v : w.Valid T.badges) :
    Book.IsHom T.kit.tokens (T.weaveBook w) (T.colBook w.b w.r.book)
      (fun A => w.inc (T.cell A)) where
  unit := by
    have e : T.cell ∅ = ⟨∅,∅⟩ := by simp [cell]
    have h : w.retract (T.cell ∅) ≫ₐ w.inc (T.cell ∅) = aid _ := by
      rw [e]; exact v.plain (Finset.empty_subset _)
    simp only [weaveBook]
    erw [Mor.seq_assoc, h, Mor.seq_aid]
  mul {A B C} p s := by
    simp only [weaveBook, colBook, Book.copies]
    apply bipro.ext_in
    intro i
    rw [Mor.seq_assoc, Mor.seq_assoc, bipro.lift_proj, ← raₐ% tMap_seq]
    exact v.compat (n.join p s) (n.fits s) i

theorem weaveBook_valid_of_col (n : T.Names) (v : w.Valid T.badges)
    (h : (T.colBook w.b w.r.book).Valid T.kit.tokens) :
    (T.weaveBook w).Valid T.kit.tokens := by
  apply (inc_isHom n v).valid h
  intro A s X f g e
  have h := congrArg (· ≫ₐ w.retract (T.cell A)) e
  erw [Mor.seq_assoc, v.split (n.fits s), Mor.seq_assoc, v.split (n.fits s),
    Mor.seq_aid, Mor.seq_aid] at h
  exact h

theorem weaveBook_mul (T : Tray) (w : Weave N Badge) (A B C) :
    (T.weaveBook w).mul A B C =
      w.inc (T.cell A) ⊗ₐ w.inc (T.cell B) ≫ₐ (T.colBook w.b w.r.book).mul A B C ≫ₐ
        w.retract (T.cell C) := by
  erw [← Mor.seq_assoc]
  simp only [weaveBook, Weave.mult, colBook, Book.copies]
  apply congrArg (· ≫ₐ w.retract (T.cell C))
  refine bipro.ext_in fun i => ?_
  erw [bipro.lift_proj, Mor.seq_assoc, bipro.lift_proj, ← raₐ% tMap_seq]
  rfl

theorem weaveBook_agrees (n : T'.Names) (s : T ⊆ T') (h : w.Same T.badges w') :
    Book.Agrees T.kit.tokens (T.weaveBook w) (T'.weaveBook w') := by
  have k := colBook_agrees n s h.base h.carrier
  have i {A} (a : A ⊆ T.kit.tokens) : ArrowEq (w.inc (T.cell A)) (w'.inc (T'.cell A)) := by
    rw [← cell_eq n s a]
    exact h.inc ((n.mono s).fits a)
  have r {A} (a : A ⊆ T.kit.tokens) : ArrowEq (w.retract (T.cell A)) (w'.retract (T'.cell A)) := by
    rw [← cell_eq n s a]
    exact h.retract ((n.mono s).fits a)
  refine ⟨fun a => (i a).src, k.unit.seq (r (Finset.empty_subset _)), fun p c => ?_⟩
  rw [weaveBook_mul, weaveBook_mul]
  exact ((i (p.left.trans c)).tensor (i (p.right.trans c))).seq ((k.mul p c).seq (r c))

end Supply.Tray
end OAI.NumberTheory.Langlands.LatticeModifications
