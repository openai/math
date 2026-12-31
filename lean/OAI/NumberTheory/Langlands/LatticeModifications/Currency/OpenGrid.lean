module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI

/-!
# Open grid: how to use the customer's display

Given natural identifications pointwise, feed the **customer's own**
pencil maps into the grid. This is before gauging the slow grid for pairing
(Stylist), and works for positive grid / pricing use on the faster side too.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.OpenGrid

open Pair
open scoped Ac
set_option autoImplicit false

variable {E : Ac.{0}}

section
variable {C : Ac.{0}} {V W D D' : AF C E}

def via (e : AI V D) (e' : AI W D') (f : AT D D') : AT V W :=
  e.hom.seq (f.seq e'.inv)

variable (e : AI V D) (e' : AI W D') (f : AT D D') (A : C)

lemma via_eq :
    (via e e' f).app A ≫ₐ (e'.app A).hom = (e.app A).hom ≫ₐ f.app A := by
  change ((e.app A).hom ≫ₐ f.app A ≫ₐ (e'.app A).inv) ≫ₐ _ = _
  simp

/-- Square checked with the display transformations themselves. -/
lemma via_iff {x y : E} (s : IsoA x (V A)) (t : IsoA y (W A)) (g : Mor x y) :
    s.hom ≫ₐ (via e e' f).app A = g ≫ₐ t.hom ↔
    (s.trans (e.app A)).hom ≫ₐ f.app A = g ≫ₐ (t.trans (e'.app A)).hom := by
  rw [← (e'.app A).hom_isIso.cancel_right, Mor.seq_assoc, via_eq, Mor.seq_assoc g,
    IsoA.trans_hom, IsoA.trans_hom, Mor.seq_assoc]

end

variable {ι : Type} {n : ι → ℕ} {p : Panel n} {C : TriCat.{0}}

section
variable (D : Raster p C E) (V : p.Point → AF C.ac E)
variable (e : ∀ i, AI (V i) (D.view i))

def raster : Raster p C E where
  view := V
  edge t k j i := via (e _) (e _) (D.edge t k j i)

theorem agrees : (raster D V e).Agrees D :=
  ⟨e, fun _ _ _ _ => via_eq _ _ _⟩

end

variable {S : Ac.{0}} {F : AF S E} {I : Type}
variable (D : Raster p C E) (v : Album F C I) (tile : p.Point → I)
variable (e : ∀ i, AI (v.view (tile i)) (D.view i))

/-- Pergola band. Dummy print arrows (no claim about compatibility
with canonical wires). -/
def band : v.Band p where
  tile := tile
  edge := (raster D (v.view ∘ tile) e).edge
  printArrow _ _ _ _ := 0

theorem band_agrees : (band D v tile e).raster.Agrees D :=
  agrees D (v.view ∘ tile) e

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.OpenGrid
