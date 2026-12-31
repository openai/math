module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Escrow

/-! Tickwise contracts lifting to germ isomorphisms -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


omit [Serre.Available.{0}]
variable {C : Ac.{0}} {x x' y y' : Germs l C}

/-- High tickwise isomorphism contract. -/
structure Contract (x y : Germs l C) where
  live : T → Prop
  high : ∀ᶠ t in l, live t
  act : ∀ t, live t → IsoA (x.obj t) (y.obj t)

namespace Contract
variable (c : Contract x x') (d : Contract y y')

open Classical in
def face : Family x x' := fun t => if h : c.live t then (c.act t h).hom else 0

theorem face_eq {t} (h : c.live t) : c.face t = (c.act t h).hom := dite_eq_left h

def gross : x ≅ x' :=
  have : IsIso (of c.face) :=
    (Germs.isIso _).mpr (c.high.mono fun t h => by rw [c.face_eq h]; exact ⟨IsoA.hom_isIso _⟩)
  asIso (of c.face)

theorem rep_hom : ∀ᶠ t in l, ∀ h, rep c.gross.hom t = (c.act t h).hom :=
  (rep_of c.face).mono fun _ e h => e.trans (c.face_eq h)

theorem rep_inv : ∀ᶠ t in l, ∀ h, rep c.gross.inv t = (c.act t h).inv := by
  filter_upwards [c.rep_hom, rep_hom_inv_id c.gross] with t e k
  intro h
  let i := c.act t h
  rw [e h] at k
  calc
    _ = i.inv ≫ₐ i.hom ≫ₐ rep c.gross.inv t := (i.inv_hom_seq _).symm
    _ = _ := (congrArg _ k).trans (Mor.seq_aid _)

theorem earn [Abel C] (f : Cuts Z x) (g : Cuts Z x')
    (h : ∀ᶠ t in l, ∀ a z, (c.act t a).hom.push (f t z) = g t z) :
    Earn f g c.gross := by
  filter_upwards [h, c.high, c.rep_hom] with t h a e
  rw [e a]
  exact h a

variable {f : x ⟶ y} {g : x' ⟶ y'} {F : Family x y} {G : Family x' y'}

theorem carry (hf : Track f F) (hg : Track g G)
    (h : ∀ᶠ t in l, ∀ a b, F t ≫ₐ (d.act t b).hom = (c.act t a).hom ≫ₐ G t) :
    Carry c.gross d.gross f g := by
  apply ((track_rep _).carry (track_rep _) hf hg).mpr
  filter_upwards [h, c.high, d.high, c.rep_hom, d.rep_hom] with t h a b i j
  rw [i a, j b]
  exact h a b

theorem draw {p : x' ⟶ x'} {P : Family x' x'} (hf : Track f F) (hp : Track p P) (hg : Track g G)
    (h : ∀ᶠ t in l, ∀ a b, Mor.IsIso (P t) ∧
      P t ≫ₐ (c.act t a).inv ≫ₐ F t ≫ₐ (d.act t b).hom = G t) :
    Draw c.gross d.gross f p g := by
  apply ((track_rep _).draw (track_rep _) hf hp hg).mpr
  filter_upwards [h, c.high, d.high, c.rep_inv, d.rep_hom] with t h a b i j
  rw [i a, j b]
  exact ⟨⟨(h a b).1⟩,(h a b).2⟩

