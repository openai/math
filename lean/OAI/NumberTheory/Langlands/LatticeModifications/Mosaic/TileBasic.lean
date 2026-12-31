module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.Order
public import OAI.NumberTheory.Langlands.LatticeModifications.Chain

/-!
# Tile: incidence of mosaics with path space

The centered condition is simply the collection of intermediate closing conditions
at polygon boundaries. The endpoint of a tile is always its source. We work on
the full lattice space.
-/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space

variable {n : ℕ} {E : Type} {w : List (Step n E)}
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {A B : CommAlgCat.{0} k}

/-- A centered chain (incidence in lattice space). -/
def Hits (a : Mosaic w) (x : chain p k w A) : Prop :=
  ∀ e v, a.Boundary e v →
    x.v v.val e = shrinkBy (exponent w e v) (x.src e)

section
variable {a : Mosaic w} {x : chain p k w A}

set_option backward.isDefEq.respectTransparency.types false in
lemma Hits.tgt (h : a.Hits x) : x.tgt = x.src := by
  funext e
  simpa [a.exponent_last] using h e _ (a.boundary_last _)

lemma Hits.map (h : a.Hits x) (φ : A ⟶ B) : a.Hits ((chain p k w).map φ x) := by
  intro e v hv
  change (lat p k n).map φ (x.v v.val e) = _
  rw [h e v hv, (lat.shrinkHom_map φ).shrink]
  rfl

end

variable (p k) (a : Mosaic w)

def tiles : Subsp (chain p k w) where
  mem := a.Hits
  map φ _ h := h.map φ

/-- Tile space. -/
abbrev tile := (a.tiles p k).space

abbrev tileChain : a.tile p k ⟶ chain p k w :=
  (a.tiles p k).ι

def tileBase : a.tile p k ⟶ latSpace p k n E :=
  a.tileChain p k ≫ chain.src p k w

lemma tileChain_src :
    a.tileChain p k ≫ chain.src p k w = a.tileBase p k := rfl

lemma tileChain_tgt :
    a.tileChain p k ≫ chain.tgt p k w = a.tileBase p k :=
  hom_ext fun _ x => Hits.tgt x.2

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
