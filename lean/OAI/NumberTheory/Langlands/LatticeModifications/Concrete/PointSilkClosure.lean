module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.PointSilk
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.SilkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.VelvetAPI.VelvetClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-!
# PointSilk closure
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {w : List (Step n E)} (a : Mosaic w)

attribute [local instance] Mosaic.VelvetAPI.proved

theorem pointSilk : ∃ g, a.PointSilk p k g := by
  have := chowField k p
  apply Mosaic.PointSilk.of_dress
  intro d
  have h := Mosaic.VelvetAPI.dress a _ d
  obtain ⟨g,hg,hs⟩ := a.silk_legit p k h
  exact ⟨_, g, h.1, hs, hg, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
