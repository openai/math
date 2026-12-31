module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Leaf
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.PointSilk
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PointSilkClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-! # Testing markers with the perfection as the shoot -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG Space _root_.CategoryTheory Wall
open scoped AG.Concrete

/-- Apply e.g. to `Center.pleat` in marker tests, or identity in bare tests. -/
theorem perfectShoot {R : Roster} {S : Shape R} (c : S.Center) {Y : Space R.k}
    (g : Y ⟶ c.carpet) (hy : BProper Y.toPt) :
    ∃ (s : c.Shoot g) (h : s.X = Y.perfection R.p),
      s.toCenter = eqToHom h ≫ perfection.proj R.p _ ∧
      c.a.PointSilk R.p R.k s.map := by
  have := chowField R.k R.p
  have := hy.rep.source
  have := ChowModelAPI.zariski Y
  obtain ⟨m,hm⟩ := pointSilk R.p R.k c.a
  obtain ⟨i,hi⟩ := hm.lift
  have hs : (g.perfection R.p ≫ i.hom) ≫ m = perfection.proj R.p Y ≫ g := by
    rw [Category.assoc, hi, Hom.perfection_proj]
  exact ⟨⟨_, _, _, ChowModelAPI.proj_equiv R.p Y, m, hm.toSilk, hs⟩, rfl,
    (Category.id_comp _).symm, hm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
