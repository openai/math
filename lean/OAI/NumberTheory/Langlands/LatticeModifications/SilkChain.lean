module

public import OAI.NumberTheory.Langlands.AG.Silk
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesOrientation
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.Grass
import OAI.NumberTheory.Langlands.LatticeModifications.PanelGeo

/-!
# Preservation of smooth models by chains
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.chain

open Set _root_.CategoryTheory AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
    [ChowBM k] [Biv (Space k)] [Orientation k]
    [FlatBasic k] [SmoothModelAPI k] [GrassChowAPI k] [Grass.API]

lemma silk (w : List (Step n E)) : Silken p (src p k w) (wordDim w) := by
  induction w with
  | nil => exact Silken.of_iso _
  | cons s u ih =>
    have hs : Silken p (src p k [s]) s.dim := by
      have := panel_zariski p k s
      have h := (panel_pe p k s).silken.comp (grass_smooth (latSpace.hasRank_red ..) _).silken
      rwa [panel_π, Nat.zero_add, s.dim_gr] at h
    have h := (ih.base (isPullback p k [s] u).flip).comp hs
    rw [left_src,Nat.add_comm] at h
    exact h

end OAI.NumberTheory.Langlands.LatticeModifications.chain
