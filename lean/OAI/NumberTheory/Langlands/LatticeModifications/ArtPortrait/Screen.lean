module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Portrait
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polarized
public import OAI.NumberTheory.Langlands.AG.WeakCone

/-! From interior prices on polarized models to ampleness on all proper
pieces simultaneously. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O}

/-- Every positive ambient price (or positive on the pixel) restricts to an
ample class on this piece. Here we test ampleness after restriction for
classes with a line representative on the piece. Together with
`BreaksLight`, every positive price is a finite nonempty strictly positive
combination of prices of actual lines that restrict to ample lines on
*every* piece (of the pixel respectively). -/
structure Backlit (p : Scene Y D) : Prop extends Display p where
  pqp : PerfectQP p.Plate
  ambient (x : EPicR Y.gd) (hx : x ∈ Y.gd.positive)
    (M : ELine (GD.discrete p.Plate))
    (eq : EPicR.pull (relay p.piece.gd) (EPicR.cls M) =
      EPicR.pull p.piece.mapGD x) : Ample M.val
  selection (x : EPicR p.s.gd) (hx : x ∈ p.s.gd.positive)
    (M : ELine (GD.discrete p.Plate))
    (eq : EPicR.pull (relay p.piece.gd) (EPicR.cls M) =
      EPicR.pull (p.r.sliceMap p.s p.a p.d) x) : Ample M.val

def BreaksLight : Prop :=
  ∀ {k : Type} [Field k] {X : Space k} {G : GD X} (x : EPicR G), x ∈ G.positive →
    ∃ (n : ℕ) (L : Fin (n+1) → ELine G) (c : Fin (n+1) → ℝ),
      (∀ i, EPicR.cls (L i) ∈ G.positive) ∧ (∀ i, 0 < c i) ∧ x = ∑ i, c i • EPicR.cls (L i)

class ScreenAPI : Prop where
  backlit {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S} {Y : Special O}
    (v : Y.Polarized) (high : (1 : ℕ∞) ≤ O.level) (p : Scene Y D) : Backlit p
  decomposition : BreaksLight

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
