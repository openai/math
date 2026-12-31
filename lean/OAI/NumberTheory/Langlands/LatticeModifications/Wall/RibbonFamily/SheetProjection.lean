module

import OAI.NumberTheory.Langlands.AG.Space.External
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.SheetLift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Broad
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo
public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest
import OAI.NumberTheory.Langlands.AG.Affine
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

/-!
# Geometry of a family with atlas parameters

Appending independent atlas coordinates doesn't spoil gildedness:
the projection is affine with unchanged-level action (cartesian),
so use the one-line-bundle consequence of tile transfer.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace RibbonFamily

open Langlands

open Crewed

private lemma sp_cart (f : O.Map P) :
    IsPullback O.spIncl f.sp f.map P.spIncl := by
  refine isPullback_of_app rfl (fun _ _ _ h _ => Subtype.ext h) ?_
  intro A x y e
  change f.map.app x = y.1 at e
  exact ⟨⟨x,(R.ram_zero_iff f.e _).mp (by rw [← f.t,e]; exact y.2)⟩,rfl,Subtype.ext e⟩

variable [ChartedAPI R.k] [LandAPI S] (f : O.Map P) {l : ℕ}

private lemma pull_gilded [GD.TileAPI R.k]
    (o : Sheet O) (p : P.Valid) (g : P.Gilded)
    (level : O.level = P.level) (q : QuasiAffine f.map) :
    O.Gilded := by
  have c := p.habit.chart_sp
  have b : P.land.gd.TileBase := GD.tileBase c ((LandAPI.fresh P.spAct).arr c).1
  let a : Special.Map f O.land P.land := ⟨_,rfl,f.sp_equivariant⟩
  have cart := a.cart_of_level level
  have t := GD.TileAmple.of_relAmple (q.base (sp_cart f)).relAmple_one c o.special P.land.gd
  refine ⟨level.symm ▸ g.pos, g.tiled.transfer b _ cart o.special (.one _) t,?_⟩
  intro w hw
  rw [← a.pull_hrz g.pos']
  exact g.tiled.positive_of_one b _ cart o.special t (g.price hw)

lemma projection [CourtyardAPI R.k] [ChartedNormalizationAPI R.k]
    [GD.TileAPI R.k] [AmpleAPI]
    (p : P.Valid) (g : P.Gilded) (level : O.level = P.level) (n : f.e = 1)
    {a : O.space ⟶ S.atlas l} (sq : IsPullback a f.map (toPt _) (toPt _)) :
    Sheet O ∧ O.Gilded := by
  let e := sq.flip.isoIsPullback _ _ (prod.isPullback ..)
  have c := Charted.of_iso e (p.charted.prod (S.atlas_pqp l).charted)
  have := prod.map_iso (𝟙 P.space) (S.script l)
  let t := asIso (prod.map (𝟙 P.space) (S.script l))
  have z := NormalP.of_iso (e ≪≫ t)
    (p.habit.normal.prod_smooth R.p p.charted (S.table_geometry l).2.1)
  have gen : O.generic = ptMap f.map ⁻¹' P.generic := by
    have h : f.map ≫ P.t = O.t :=
      hom_ext fun _ x => (f.t x).trans (by erw [n,Ground.ram_one])
    rw [Layer.generic,← h,ptMap_comp',Set.preimage_comp]
    rfl
  have d : Dense O.job.nz := by
    rw [← O.generic_job,gen]
    exact p.habit.dense.preimage ((S.broad_atlas l).base sq).isOpenMap
  have cart := sp_cart f
  have s : Sheet O := by
    refine ⟨⟨c,z,d⟩,c.pullback p.habit.chart_sp p.charted cart,p.habit.closed.base cart.flip,?_⟩
    rw [cart.range_ptMap, p.habit.range,gen,Set.preimage_compl]
  have aff := ((S.table_affine l).perfection R.p).of_iso (asIso (S.script l)).symm
  exact ⟨s,pull_gilded f s p g level ((aff.affine .pt _).base sq).quasiAffine⟩

end RibbonFamily
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
