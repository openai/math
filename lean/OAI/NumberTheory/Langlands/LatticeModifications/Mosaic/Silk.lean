module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Moss
public import OAI.NumberTheory.Langlands.LatticeModifications.BSSpace

/-!
# Silk: identifying the Moss fiber with Velvet
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open AG _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w) [Finite E]
open Space

variable [ChowBM k] [Biv (Space k)] [Orientation k] [TileOrientation p k n E]

structure Silk (g : a.moss p k ⟶ a.velvet k) : Prop where
  equiv : BEquiv g
  post : (a.mossOrient p k).post g (show g ≫ toPt _ = _ from Subsingleton.elim ..)
    = flatOp (toPt _)
  tint (i : Fin w.length) :
    A.pull g (c1 (a.ruff k i)) = a.tint p k (a.mossTile p k) i

variable (n E) in
class MossVelvetLaw : Prop where
  silk {w : List (Step n E)} (a : Mosaic w) : ∃ g, a.Silk p k g


end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
