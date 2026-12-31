module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Intersection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeAPI
public import OAI.NumberTheory.Langlands.AG.RowsAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Sound
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Skiff.Valid.Coords
import OAI.NumberTheory.Langlands.AG.ECy.Top
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Auditing the total-space orientation
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space

variable {R : Roster} [ChartDimAPI R.k] {S : Shape R} {O : Layer S}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ECyAPI R.k] [Brooke.Sound R]

/-- Orienting only off the special fiber nevertheless suffices. -/
lemma Oriented.eq {M : Farm O} {P : Payload R.k} {W : M.Skiff P} (h : W.Valid)
    {θ θ'} (x : Oriented W θ) (y : Oriented W θ') : θ = θ' := by
  let := h.neZero
  let j := (M.space.onSet h.hull.generic).ι
  have hj : OpenImm j := openImm_onSet h.hull.open_generic
  have rj : Set.range (ptMap j) = h.hull.generic := range_ptMap_onSet _
  obtain ⟨U,u,hu,surj⟩ := (h.fertile.chart.openImm hj).atlas
  have hc := hu.comp hj.etale
  have gen : Set.range (ptMap ((u ≫ j) ≫ W.base)) ⊆ O.generic := by
    rintro _ ⟨a,rfl⟩
    rw [ptMap_comp, ptMap_comp]
    exact rj.subset ⟨ptMap u a,rfl⟩
  refine ECy.eval_injective h.fertile.chart h.fertile.dim hc ?_
    ((x hc gen).trans (y hc gen).symm)
  intro z hz
  obtain ⟨a,rfl⟩ := rj.symm.subset (h.full.toGoodSize.top z hz)
  obtain ⟨b,rfl⟩ := surj a
  exact ⟨b,ptMap_comp ..⟩

variable [GD.TileAPI R.k] [Cup.API R.k]
  [S.RateAPI] [RowsAPI R.k] [R.Valid] [Reading.Steam R.k] [WeightAtlasAPI R] [BrookeAPI R]
  [S.BedAPI] [S.Canvas] [S.OrbitLaw]

public lemma geometric {C : Cadastre S} (hc : C.Valid)
    {M : Farm O} {P : Payload R.k} {W : M.Skiff P} (h : W.Valid)
    (tiled : M.special.gd.Tiled)
    {D : Setting R} {r : Reading D O} {ν} (hν : D.Balanced ν) :
    Calibrated C r ν W (W.revenue (r.rate ν)) := by
  have : NeZero O.level := ⟨h.high.ne'⟩
  have hr := Shape.RateAPI.rated r h.layer hν
  have hh := h.facts
  have oriented : Oriented W W.current := fun hu hg => hh.eval hu hg
  have hm := hh.minted hr.valid
  have hp : Present (O.fdim (S.dim + P.dim)) M.special.gd M.special.map :=
    ⟨h.fertile.stage,h.fertile.spdim⟩
  refine ⟨h,(fun hu hg => h.chart_coords hu hg Brooke.Bay.generic),
    ⟨W.current,oriented,fun _ ho => Oriented.eq h ho oriented⟩,
    facts hc h.layer hr,rfl,hp,tiled,hm.top,hm.covers, ?_, ?_⟩
  · intro i v hv
    obtain ⟨x,he,ht⟩ := hm.top i
    have root : M.param.RootPoint (ptMap M.spIncl x) := by
      unfold Parameter.RootPoint
      rw [← h.fertile.range]
      refine ⟨Set.mem_range_self _, ?_⟩
      rintro _ ⟨y,rfl⟩ hs
      have iff := h.fertile.closed.pt.isInducing
      exact iff.specializes_iff.mpr
        (Cup.top_min hp.dim ht (iff.specializes_iff.mp hs))
    exact root.eval_unique h.fertile.chart h.fertile.normal h.fertile.good.dense
      (hv.trans he.symm) he.symm
  intro i x hx θ hθ ls hl
  have ex : x = (M.rowTable (S.dim + P.dim)).point i :=
    h.fertile.closed.pt.injective (hx.trans (h.fertile.rowTable_valid.center i).symm)
  rw [ex, Oriented.eq h hθ oriented]
  change Computes _ _ _ _ _ (M.depositCell _ W.current i) ls
    (((S.dim + P.dim).factorial : ℝ) * (M.mint _ W.current _).mass ls i)
  change ls.length = S.dim + P.dim at hl
  erw [M.mint_mass _ _ _ _ hl, mul_div_cancel₀ _ (by positivity)]
  refine computes hc h.layer hr _ _ hp ?_ (fun x _ => (facts hc h.layer hr).port hp tiled x)
  rw [hl]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
