module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Raster
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RainDrops
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hose

/-! # Raster proof -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Wall _root_.CategoryTheory IsLocalRing AG

lemma raster (R : Roster) [ChartedAPI R.k] : Raster R := by
  refine ⟨fun h => Badge.smul_domain _ _ h,?_⟩
  intro S O A B v ha hb f hf x y e k
  have := hb.isLocal
  let ρ : B ⟶ CommAlgCat.of R.k (ResidueField B) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k B (ResidueField B))
  have u : IsLocalHom ρ.hom := ⟨fun _ => (isUnit_map_iff (residue B) _).mp⟩
  refine Subtype.ext (v.hose ha (f ≫ ρ)
    ⟨fun _ h => hf.1 _ (u.1 _ h)⟩
    (Prod.ext (x.2.trans y.2.symm) e) ?_)
  rw [O.space.map_comp,O.space.map_comp]
  exact congrArg (fun z : O.sp B => O.space.map ρ z.val) k

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
