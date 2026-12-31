module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.LoomCollect
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.LoomPolish
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.LoomEntry
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Workshop.Full

/-!
# Estate tilings
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
open AG Pillar Orchard

section
variable {R : Roster} {S : Shape R} {B : Bunker S}
variable [ChartDimAPI R.k] [GD.TileAPI R.k] [ProperDescent R.k]
variable {σ : Type} [Finite σ] {E : B.Estate σ} {D : B.Ledger}

private lemma ready (s : E.Sound) (p : D.Paid) : (E.loom D).Ready :=
  s.loom_ready p (s.loom_polish D) (s.collects p)

end

public theorem proveEstateAPI (G : Ground)
    [ChartDimAPI G.k] [GD.TileAPI G.k] [ProperDescent G.k] :
    EstateAPI G where
  tiler s p i r := Workshop.tiler (ready s p) (s.sanction _ i r)
  mix s p t q g := Workshop.mixable (ready t q) (ready s p) (g.accepts _ _ s t)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
