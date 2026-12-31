module

public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Transmission
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bakery
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Growing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtParcel
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.Pure
import OAI.NumberTheory.Langlands.AG.GD.TilePort
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.GD.FreshHull
import OAI.NumberTheory.Langlands.AG.GD.WhiskerLine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
import OAI.NumberTheory.Langlands.MeadowIso
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside

/-!
# Baking

Constant payload over layers; tiling and skiff validity; rate readout.
-/
public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands
open _root_.CategoryTheory Langlands.AG Space Crewed

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Space R.k}

section

variable [CourtyardAPI R.k] [ChartedNormalizationAPI R.k] [ChartedAPI R.k]

private lemma prod_model {k : Type} [Field k] [ChartedNormalizationAPI k]
    {X Y Z : Space k} (hx : Charted X) (hn : NormalP X)
    {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (i : Y ≅ Z.perfection p) (hs : Smooth (toPt Z)) : NormalP (X ×ₛ Y) := by
  have := prod.map_iso (𝟙 X) i.hom
  exact .of_iso (asIso (prod.map (𝟙 X) i.hom)) (hn.prod_smooth p hx hs)

lemma Layer.Valid.prod_normal (h : O.Valid) (hx : Charted X) (hn : NormalP X) :
    NormalP (O.space ×ₛ X) := by
  have ha := prod_model hx hn (asIso (S.script O.level)) (S.table_geometry O.level).2.1
  have hl := prod_model (hx.prod (S.atlas_pqp O.level).charted) ha
    (R.lineMeadow ≪≫ asIso (R.meadowPerf Unit))
    (CourtyardAPI.layout (OpenImm.of_isIso (𝟙 _))).2.1
  have ht : NormalP ((R.line ×ₛ S.atlas O.level) ×ₛ X) :=
    .of_iso
      { hom := prod.lift (prod.lift prod.snd (prod.fst ≫ prod.snd)) (prod.fst ≫ prod.fst)
        inv := prod.lift (prod.lift prod.snd (prod.fst ≫ prod.snd)) (prod.fst ≫ prod.fst)
        hom_inv_id := rfl
        inv_hom_id := rfl } hl
  obtain ⟨U, f, hf, hs⟩ := h.charted.atlas
  refine (ht.etale ((h.etale hf).base (prod.map_fst_pb _ X))).descend
    (hf.etale.base (prod.map_fst_pb f X)) ?_
  intro x
  change x ∈ Set.range _
  rw [(prod.map_fst_pb f X).flip.range_ptMap]
  exact hs _

end

private lemma payload_flat {k : Type} [Field k] [ChartedAPI k] {U : Space k} (hu : PerfectQP U) :
    Flat (toPt U) := by
  have := hu.qcSepScheme
  have h : Flat (toPt U ≫ (ptIso k).hom) := .of_onCharts
    (fun _ _ _ => (flat_from_field _ (Field.toIsField k)).spec)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    h.comp ((OpenImm.of_isIso (ptIso k).inv).locally _)

private lemma dense_payload {k : Type} [Field k] [ChartedAPI k] {U V : Space k}
    (hu : Charted U) (hv : PerfectQP V)
    {s : Set U.Pt} (hs : IsOpen s) (d : Dense s) :
    Dense (ptMap (prod.fst (Y := V)) ⁻¹' s) := by
  intro x
  obtain ⟨y, hy⟩ :=
    (hu.openImm (openImm_onSet hs)).hasDimAtlas.dense_lift
      (f := (U.onSet s).ι) (by rwa [DenseRange, range_ptMap_onSet]) (ptMap prod.fst x)
  obtain ⟨z, hz, e⟩ := hu.hasDimAtlas.goingDown
    ((payload_flat hv).base (prod.isPullback U V).flip) hy
  apply Specializes.mem_closed hz isClosed_closure
  exact subset_closure (show ptMap prod.fst z ∈ s by
    rw [e]; exact (range_ptMap_onSet _).subset (Set.mem_range_self _))

namespace Parcel

variable [ChartDimAPI R.k] [CourtyardAPI R.k] [ChartedNormalizationAPI R.k]
    [GD.TileAPI R.k] [LandAPI S] [ClimateAPI S] [CrownAPI S]

lemma season
    (hc : ∀ ⦃O : Layer S⦄, O.Valid → ∀ ⦃T⦄ ⦃Y : Model O T⦄, Y.farm.job.Clean → Y.farm.Climate)
    (ho : O.Valid) (g : O.Gilded) (h : (1 : ℕ∞) ≤ O.level)
    {d} (p : Parcel X d) {P : (S.gd 1).Action (prod.fst (Y := X))}
    (tw : Towel P) :
    Model.Season (Reframe.deck (O.yacht_one h) P) d := by
  let Y : Model O 0 := Reframe.deck (O.yacht_one h) P
  have c : Y.farm.Climate := by
    refine hc ho ⟨ho.charted.prod p.pqp.charted, ho.prod_normal p.pqp.charted p.normal, ?_⟩
    have dd : Dense Y.generic :=
      dense_payload ho.charted p.pqp (by
        rw [O.generic_eq 0]
        exact (QC.Sec.isClosed_zeroSet _ (h := (QC.Line.one _).isLine.isBundle)).isOpen_compl)
        ho.habit.dense
    rw [Model.generic_eq] at dd
    exact dd
  refine Model.season_of_pure ho g.pos c (p.proper.base (prod.isPullback ..).flip) ?_ ?_
  · rw [add_right_comm]
    exact ho.charted.pureDim_prod p.pqp.charted ho.habit.pure p.pure
  obtain ⟨L, a, M, e⟩ := tw
  let N : ELine Y.gd := M.pull (Reframe.watches_deck (O.yacht_one h) P).map
  have n : RelAmple Y.map N.val := by
    change RelAmple Y.map (M.val.pull _)
    rw [e]
    exact a.base (prod.isPullback ..).flip
  have b := (LandAPI.fresh O.spAct).toAiry.tileBase ho.habit.chart_sp
  exact g.tiled.transfer b Y.special.gdMap Y.special.equivariant.actor_cart
    c.sp (N.pull Y.gdSp)
    (.of_relAmple (n.base (pb.isPullback ..)) ho.habit.chart_sp c.sp _)

end Parcel
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Hoist
open _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    {S : Shape R} {O : Layer S} {f : Fan S} {w : f.Wrap}
    {h : (1 : ℕ∞) ≤ O.level} {X : Model O 0} (a : X.Hoist (w.yachtModel O h))

lemma exists_readout :
    ∃ r : a.yachtSkiff.Readout (w.pier h), ∀ p g j,
      EPicR.pull r.actor (w.pierBill h p g j) =
        EPicR.pull a.special.gdMap (w.billY O h p g j) := by
  let Y := w.yachtModel O h
  let U := a.special.gdMap.trans (Y.gdSp.trans (w.watches_yacht O h).map)
  have e : X.special.baseMap.arr ≫ (S.forgetMap h).arr = U.arr ≫ w.hull.map.arr := by
    change _ = a.special.gdMap.arr ≫ Y.gdSp.arr ≫ (Y.yacht_one h).map.arr
    rw [yacht_one_sp_arr, a.special.arr_low, Special.lowMap_arr]
  obtain ⟨V, ha, hp⟩ := w.hull.exists_map_whisker _ U _ e
  refine ⟨⟨_, V, rfl, ha, rfl⟩, fun p g j => (hp _).trans ?_⟩
  rw [← w.pull_hullBill, ← EPicR.pull_comp, ← EPicR.pull_comp]
  rfl

lemma yachtSkiff_pair : a.yachtSkiff.pair = a.map :=
  Space.prod.hom_ext ((prod.lift_fst ..).trans a.over.symm) (prod.lift_snd ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Hoist

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} [ChartedAPI R.k] [GD.TileAPI R.k]

lemma Season.fertile {T} {X : Model O T} {d} (s : X.Season d) :
    X.farm.Fertile (S.dim + d) where
  chart := s.climate.charted
  dim := s.dim
  normal := s.climate.normal
  airy := s.climate.fresh.toAiry
  good := s.day.good
  closed := s.climate.closed
  range := s.climate.range
  stage := ⟨s.climate.sp, s.proper_special, _, X.special.equivariant.actor_cart⟩
  spdim := s.dim_sp
  port := s.day.tiled.port_eq_top (s.day.airy.tileBase s.day.chart)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

lemma Hoist.yachtSkiff_valid {f : Fan S} {w : f.Wrap}
    {h : (1 : ℕ∞) ≤ O.level} {X : Model O 0} {a : X.Hoist (w.yachtModel O h)}
    (p : f.yachtLoad.Valid) (ha : a.Noble) (s : X.Season S.dim) :
    a.yachtSkiff.Valid where
  layer := s.layer
  high := s.high
  payload := p
  param := rfl
  cart := pb.isPullback ..
  proper := a.yachtSkiff_pair.symm ▸ ha.proper
  iso := by
    rw [a.yachtSkiff_pair]
    change IsoAbove _ (w.yachtModel O h).generic
    rw [Model.generic_eq]
    exact ha.iso
  fertile := s.fertile

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Filter Crewed

variable {R : Roster} {S : Shape R} {f : Fan S}
variable [ChartDimAPI R.k] [GD.TileAPI R.k] [CourtyardAPI R.k] [LandAPI S]
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

namespace Fan.Wrap

lemma pier_tile (w : f.Wrap) {l : ℕ} (h : (1 : ℕ∞) ≤ l)
    (p : PerfectQP f.yacht) (tw : Towel w.hull) (t : (S.gd l).Tiled) :
    (w.pier h).gd.TileBase ∧ (w.pier h).gd.Tiled := by
  have x := (S.atlas_pqp l).charted
  have y := x.prod p.charted
  have b := (LandAPI.fresh (S.atlasAct l)).toAiry.tileBase x
  have c := (w.pier_valid h).cart
  refine ⟨b.pull _ c y, ?_⟩
  obtain ⟨L, a, M, e⟩ := tw
  let N := M.pull (w.hull.equivariant_whisker (S.forgetMap h)).map
  refine t.transfer b _ c y N (.of_relAmple ?_ x y _)
  change RelAmple prod.fst (M.val.pull _)
  rw [e]
  exact a.base (prod.isPullback ..).flip

end Fan.Wrap

variable [ChartChow R.k] [Good (pt R.k)]
  [S.WeightLaw] [S.RateAPI] [BrookeAPI R] [SeasonAPI S]

private lemma baked {w : f.Wrap} {d} {O : Layer S}
    (h : S.Fits 1 O.level) (cal : w.Calibrated d)
    (yacht : (w.yachtModel O h.le).Season S.dim)
    (sail : (w.sailModel O h.le).Season S.sailDim)
    (p : f.yachtLoad.Valid) (tw : Towel w.hull)
    (t : (S.gd O.level).Tiled) :
    w.Baked d O h.le := by
  have : NeZero O.level := ⟨Nat.ne_zero_of_lt yacht.high⟩
  have valid : ∀ {X : Model O 0} {a : X.Hoist (w.yachtModel O h.le)},
      a.Noble → a.yachtSkiff.Valid :=
    fun ha => Model.Hoist.yachtSkiff_valid p ha (yacht.refine ha)
  refine ⟨sail, yacht, valid, fun ha _ r _ hν => (valid ha).minted r hν, ?_⟩
  intro X a ha D r ν hν p' g j
  obtain ⟨b, t'⟩ := w.pier_tile h.le p.pqp tw t
  obtain ⟨i, e⟩ := a.exists_readout
  rw [← e, ← cal h t t']
  exact (valid ha).nominal_rate (w.pier_valid h.le) i _ (t'.mem_port b _) r hν

lemma bakeAPI_of_raw
    [ChartedNormalizationAPI R.k] [CrownAPI S] [ClimateAPI S] [ParcelAPI S] [S.YachtAPI]
    (hc : ∀ ⦃O : Layer S⦄, O.Valid → ∀ ⦃T⦄ ⦃Y : Model O T⦄, Y.farm.job.Clean → Y.farm.Climate)
    (raw : ∀ᶠ level : ℕ in atTop, (S.gd level).Tiled) : BakeAPI S where
  exists_bakery pos rk f := by
    obtain ⟨w, d, run, cal⟩ := Shape.YachtAPI.calibrated pos rk f
    obtain ⟨s, y⟩ := ParcelAPI.towel pos w
    refine ⟨w, d, run, ?_⟩
    obtain ⟨l, hl⟩ := eventually_atTop.mp raw
    filter_upwards [eventually_ge_atTop l, eventually_ge_atTop (1 + S.buffer),
      CrownAPI.eventually_gilded (S := S)] with n hn hb hg
    intro O ho h hi
    have fits : S.Fits 1 O.level := ⟨by simp, by
      rw [Shape.throttle]; exact_mod_cast hb.trans h⟩
    exact baked fits cal
      (Parcel.season hc ho (hg ho h) hi (ParcelAPI.yacht pos f) y)
      (Parcel.season hc ho (hg ho h) hi (ParcelAPI.sail pos) s)
      (Shape.YachtAPI.valid pos f) y (hl O.level (hn.trans h))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
