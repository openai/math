module
public import OAI.Yamabe.Surgery.BlockGeometry.Formulas
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCalibration
public import OAI.Yamabe.Surgery.CoframePairIdentities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import OAI.Yamabe.Surgery.ArcTorus.RestorationBand
public import OAI.Yamabe.Surgery.ProductGeometry.SurfacePants

namespace OAI

/-!
# Gluing the recipes

Given a Parameters, we realize the prescriptions on all strata
(`Parameters.build`). We also calculate the recipe in certain one-deep
regions (`Assembled.band`).

First we show that each lower-stratum recipe agrees with the
higher-stratum recipe at nearby fixed points of the higher
stratum. The momenta which become positive there separate
from the bottom scales; the recipes simplify to match.

* Corner → edge: matches plain toric.
* Corner → bulk: toric is the product cusp there.
* Edge → bulk: the edge panel is the cusped model there.

For all of these we are checking ambient germ agreement as
R tends to infinity, uniformly with respect to threshold.
This allows the `glue` result of `Germ` to be applied.
-/

@[expose] public noncomputable section
namespace Yamabe.Surgery.BlockGeometry

open Set Filter Topology
open Manifolds hiding pullForm
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

open ProductGeometry BlockPoint
open Klein (width)
open Seam (rotLo)
open CornerCoord (box)
open ToricCorner (thin)

/-!
## Diagonal toric formula at corners

If we are where the plain formula holds, and shear amount on that ray is
zero, we have a product as germs. The active pin only appears in the ray
coordinate. In particular the second ray (always target) can be used.
-/

section

variable {C S R ε δ : ℝ} {f : SectorFamily} {a : ToricCorner.Sector} {z : CornerCoord}

theorem toric_first (hf : ToricCorner.SectorConditions C S R ε δ f)
    (ha : a.Valid)
    (hz : z ∈ quad)
    (hy : 0 < z.2.1)
    (hamt : a.x.seam.amt = 0)
    (edge : δ ≤ z.2.1 ∨ (a.x.pace = .special ∧ thin R (0.55*S) ≤ z.2.1)) :
    Same z (toric f a)
      (fun _ y => SurfaceCalibration.prod (pinchedCollar (a.x.pace.base S R) y.1.1) (cusp y.2.1)) := by
  apply (toric_plain hf ha hz edge).trans
  unfold Same
  filter_upwards [(continuous_snd.fst.tendsto z).eventually (lt_mem_nhds hy)] with y hy D
  exact weave_plain (a.x.pace.base_pos ..) hy hamt

theorem toric_second (hf : ToricCorner.SectorConditions C S R ε δ f) (s : Sector)
    (hz : z ∈ quad)
    (hx : 0 < z.1.1)
    (edge : δ ≤ z.1.1 ∨ (s.prev.ray.pace = .special ∧ thin R (0.55*S) ≤ z.1.1)) :
    Same z (toric f s.toricLabel)
      (fun _ y => SurfaceCalibration.prod (cusp y.1.1) (pinchedCollar (s.prev.ray.pace.base S R) y.2.1)) := by
  apply (toric_swap hf s.valid_toricLabel hz).trans
  have h := toric_first hf s.valid_toricLabel.swap (swap_quad hz) hx rfl edge
  apply (h.pull (show ContinuousAt Prod.swap z from continuous_swap.continuousAt)).trans
  exact Eventually.of_forall fun y _ => by
    rw [SignedCalibration.pullFamily, SignedCalibration.pullField, corner_swap_diff]
    exact SurfaceCalibration.pull_prod_swap _ _

/-- With both momentum coordinates limiting to positive, both profiles
are cusp profiles. -/
theorem Parameters.cusp_corner (p : Parameters) (s : Sector)
    (hx : 0 < z.1.1) (hy : 0 < z.2.1) :
    Agrees quad z (p.piece s.toricLabel)
      (fun _ _ y => SurfaceCalibration.prod (cusp y.1.1) (cusp y.2.1)) := by
  obtain ⟨u, up, hux⟩ := exists_between hx
  obtain ⟨v, vp, hvy⟩ := exists_between hy
  unfold Agrees
  filter_upwards [time p.toric, time (p.shrink.eventually (gt_mem_nhds up)),
    time ((p.pitch_small s.prev.edge).eventually (gt_mem_nhds vp)),
    space ((continuous_fst.fst.tendsto z).eventually (lt_mem_nhds hux)),
    space ((continuous_snd.fst.tendsto z).eventually (lt_mem_nhds hvy)), here]
    with ⟨R, y⟩ hf hd hp hx hy hq
  apply (toric_second hf s hq (up.trans hx) (.inl (hd.trans hx).le)).trans
  unfold Same
  filter_upwards [(continuous_snd.fst.tendsto y).eventually (lt_mem_nhds hy)]
    with y' hy' D
  rw [p.base_pitch, pinchedCollar_cusp (p.pitch_pos ..) ((hp.trans hy').trans_le (le_abs_self _))]

theorem Parameters.exceptional (p : Parameters) {R : ℝ}
    (hf : ToricCorner.SectorConditions p.C p.S R p.ε (p.δ R) (p.f R))
    {s : Sector} (hs : s.fan = 4) (D : ℝ) (hz : z ∈ quad) :
    p.piece s.toricLabel R D z = SurfaceCalibration.prod (pinchedCollar (thin R 1) z.1.1) (pinchedCollar (thin R 1) z.2.1) := by
  have eq := (hf.point D s.valid_toricLabel (p := ToricCorner.momentum z) hz.1 hz.2).exceptional (by simp [hs])
  unfold Parameters.piece BlockGeometry.toric
  rw [eq]
  exact weave_pairPin (ToricCorner.thin_pos ..)

end

/-!
## Corner formula overlaps with edge formulas

The overlaps are at points where one momentum tends to zero and the other
is standard positive. Here the toric recipe equals a plain (sheared) model,
and this is also what the edge recipe gives.
-/

def cylinder (i : Fin 3) : CornerCoord → CollarProduct :=
  Prod.map id (Pants.cuff i)

theorem cylinder_localDiffeomorphismAt (i : Fin 3) {z : CornerCoord} (hz : |z.2.1| < width) :
    LocalDiffeomorphismAt ⊤ (cylinder i) z :=
  LocalDiffeomorphismAt.prodMap (x := z.1) LocalDiffeomorphismAt.id (Pants.cuff_invLocalDiffeomorphismAt i hz).localDiffeomorphismAt

namespace Parameters

variable (p : Parameters) {z : CornerCoord}

/-- The toric formula is plain for standard positive second momentum. -/
theorem eventually_plain {a : ToricCorner.Sector} (ha : a.Valid) (hy : 0 < z.2.1) :
    ∀ᶠ t in near quad z, Same t.2 (p.piece a t.1)
      (fun _ y => ToricCorner.signedCalibration (a.x.seam.plain (a.x.pace.base p.S t.1)) (ToricCorner.momentum y)) := by
  obtain ⟨b, bp, by'⟩ := exists_between hy
  filter_upwards [time p.toric, here, time (p.shrink.eventually (gt_mem_nhds bp)),
    space ((continuous_snd.fst.tendsto z).eventually (lt_mem_nhds by'))]
    with t h ht hb hb'
  exact toric_plain h ha ht (.inl (hb.trans hb').le)

private theorem agree_face (E : Edge) (i : Fin 3)
    {a : ToricCorner.Sector} (ha : a.Valid)
    (hp : ∀ R, a.x.pace.base p.S R = p.pitch E.cut R)
    {amt : Fin 3 → ℝ} (ht : CollarSystem.ToricConditions (p.panels E) amt)
    (h : a.x.seam.amt = amt i)
    (hx : z.1.1 = 0) (hy : 0 < z.2.1) (hs : z.2.1 < rotLo) :
    Agrees quad z (p.piece a) (along (cylinder i) (p.face E)) := by
  unfold Agrees
  filter_upwards [p.eventually_plain ha hy, p.change_pitch E.cut (ht i a.x.seam h hx hy hs)]
    with t hp' ht
  rw [hp] at hp'
  apply hp'.trans
  exact Eventually.mono ht fun _ he _ => he.symm

/-- In sector coordinates (or swapped coordinates), compare with the edge
formula, also tracking the pull through the chart transition. -/
private theorem overlap (E : Edge) (i : Fin 3)
    {a : ToricCorner.Sector} (ha : a.Valid)
    (hp : ∀ R, a.x.pace.base p.S R = p.pitch E.cut R)
    {amt : Fin 3 → ℝ} (ht : CollarSystem.ToricConditions (p.panels E) amt)
    (h : a.x.seam.amt = amt i)
    (hz : z ∈ box width)
    (hx : z.1.1 = 0) (hy : 0 < z.2.1) (hs : z.2.1 < rotLo) :
    Agrees quad z (p.piece a)
      (along (E.map ∘ cylinder i) (p.formula (.edge E))) := by
  apply (p.agree_face E i ha hp ht h hx hy hs).trans
  symm
  have hc := (cylinder_localDiffeomorphismAt i hz.2).smoothAt
  have he := E.chart (x := cylinder i z) hz.1
  apply (along_along (p.face E) (he.smoothAt.comp hc) he.inv_smoothAt).trans
  exact along_congr _ (hc.continuousAt.eventually he.left)

theorem overlap_first (s : Sector)
    (hz : z ∈ box width)
    (hx : z.1.1 = 0) (hy : 0 < z.2.1) (hs : z.2.1 < rotLo) :
    Agrees core (sectorMap s z) (p.formula (.tip s)) (p.formula (.edge (.first s.edge))) := by
  apply (agree_chart (invLocalDiffeomorphismAt_sectorMap s hz) (sector_maps s hz)).mpr
  have h : s.ray.seam.amt = -(s.edge.twist s.cuff : ℝ) := by
    simp [ToricCorner.Seam.amt]
  exact p.overlap (.first s.edge) s.cuff s.valid_toricLabel (p.base_pitch s)
    (p.collars.source_toric _) h hz hx hy hs

theorem overlap_second (s : Sector)
    (hz : z ∈ box width)
    (hy : z.2.1 = 0) (hx : 0 < z.1.1) (hs : z.1.1 < rotLo) :
    Agrees core (sectorMap s z) (p.formula (.tip s)) (p.formula (.edge (.second s.second))) := by
  apply (agree_chart (invLocalDiffeomorphismAt_sectorMap s hz) (sector_maps s hz)).mpr
  apply (p.piece_swap s.valid_toricLabel z).trans
  have ov : Agrees quad z.swap (p.piece s.toricLabel.swap)
      (along (sectorMap s ∘ Prod.swap) (p.formula (.edge (.second s.second)))) :=
    p.overlap (.second s.second) s.edge.cuff s.valid_toricLabel.swap (p.base_pitch s.prev)
      (p.collars.target_toric _) rfl ⟨hz.2, hz.1⟩ hy hx hs
  apply (ov.pull LocalDiffeomorphismAt.swap.smoothAt (.of_forall fun _ => swap_quad)).trans
  have hg : SmoothAt ⊤ (sectorMap s ∘ Prod.swap) z.swap :=
    SmoothAt.comp_of_eq (localDiffeomorphismAt_sectorMap s hz).smoothAt LocalDiffeomorphismAt.swap.smoothAt rfl
  exact along_along _ LocalDiffeomorphismAt.swap.smoothAt hg

end Parameters

/-! ## Overlaps with bulk -/

namespace Parameters

variable (p : Parameters)

theorem face_cusped (E : Edge) {x : CollarProduct} (hx : x.2 ∈ interior Pants.core) :
    ∀ᶠ t in near half x, p.pitch E.cut t.1 ^ (0.6 : ℝ) ≤ t.2.1.1 →
      Same t.2 (p.face E t.1) (fun _ => CollarSystem.cusped) := by
  filter_upwards [p.change_pitch E.cut ((p.panels_ok E).band hx)] with t h ht
  exact Eventually.mono (h ht) fun _ h _ => h

theorem agree_cusped (E : Edge) {x : CollarProduct} (h : 0 < x.1.1) (hx : x.2 ∈ interior Pants.core) :
    Agrees half x (p.face E) (fun _ _ => CollarSystem.cusped) := by
  have ht : Tendsto (fun R => p.pitch E.cut R ^ (0.6 : ℝ)) atTop (𝓝 0) := by
    exact (p.pitch_small E.cut).rpow_const_nhds_zero (by norm_num)
  obtain ⟨u, hu, hux⟩ := exists_between h
  unfold Agrees
  filter_upwards [p.face_cusped E hx, time (ht.eventually (gt_mem_nhds hu)),
    space ((continuous_fst.fst.tendsto x).eventually (lt_mem_nhds hux))]
    with t ht hr hx using ht (hr.trans hx).le

end Parameters

private theorem rot_width : rotLo < width := by norm_num [rotLo, width]

private theorem rot_pos : 0 < rotLo := by norm_num [rotLo]

private theorem cuff_cusp (i : Fin 3) {z : Cyl} (hz : z.1 ∈ Ioo 0 rotLo) :
    SurfaceCalibration.pull (diff (Pants.cuff i) z) (pantsStatic (Pants.cuff i z)) = cusp z.1 := by
  have h : |z.1| < rotLo := by rw [abs_of_pos hz.1]; exact hz.2
  rw [pantsStatic_cuff i (h.trans rot_width)]
  exact converted_cusp (abs_pos.mpr hz.1.ne') hz.1.ne'
    (h.le.trans (by norm_num [rotLo, convertWidth]))

private theorem edge_cusp (E : Edge) (R D : ℝ) (x : CollarProduct) (hx : x.1.1 ∈ Ioo 0 rotLo) :
    along E.map bulk R D x = CollarSystem.cusped x := by
  have hw : |x.1.1| < width := by
    rw [abs_of_pos hx.1]
    exact hx.2.trans rot_width
  cases E with
  | first e =>
    have h : diff (firstMap e) x =
        (diff (Pants.cuff e.cuff) x.1).prodMap (ContinuousLinearMap.id ℝ _) :=
      ContinuousLinearMap.ext (diff_firstMap e hw)
    change SignedCalibration.pull (diff (firstMap e) x)
      (SurfaceCalibration.prod (pantsStatic (Pants.cuff e.cuff x.1)) (pantsStatic x.2)) = _
    rw [h, SurfaceCalibration.pull_prodMap, SurfaceCalibration.pull_id, cuff_cusp _ hx]
    rfl
  | second e =>
    have h : diff (secondMap e) x =
        (ContinuousLinearEquiv.prodComm ℝ _ _).toContinuousLinearMap ∘L
          ((diff (Pants.cuff e.cuff) x.1).prodMap (ContinuousLinearMap.id ℝ _)) :=
      ContinuousLinearMap.ext (diff_secondMap e hw)
    change SignedCalibration.pull (diff (secondMap e) x)
      (SurfaceCalibration.prod (pantsStatic x.2) (pantsStatic (Pants.cuff e.cuff x.1))) = _
    rw [h, SignedCalibration.pull_comp, SurfaceCalibration.pull_prod_swap, SurfaceCalibration.pull_prodMap, SurfaceCalibration.pull_id,
      cuff_cusp _ hx]
    rfl

private theorem sector_cusp (s : Sector) (R D : ℝ) (z : CornerCoord)
    (hx : z.1.1 ∈ Ioo 0 rotLo) (hy : z.2.1 ∈ Ioo 0 rotLo) :
    along (sectorMap s) bulk R D z = SurfaceCalibration.prod (cusp z.1.1) (cusp z.2.1) := by
  have hw : z ∈ box width :=
    CornerCoord.box_mono rot_width.le
      ⟨by rw [abs_of_pos hx.1]; exact hx.2, by rw [abs_of_pos hy.1]; exact hy.2⟩
  have h : diff (sectorMap s) z =
      (diff (Pants.cuff s.edge.cuff) z.1).prodMap (diff (Pants.cuff s.cuff) z.2) :=
    ContinuousLinearMap.ext (diff_sectorMap s hw)
  change SignedCalibration.pull (diff (sectorMap s) z)
    (SurfaceCalibration.prod (pantsStatic (Pants.cuff s.edge.cuff z.1)) (pantsStatic (Pants.cuff s.cuff z.2))) = _
  rw [h, SurfaceCalibration.pull_prodMap, cuff_cusp _ hx, cuff_cusp _ hy]

namespace Parameters

variable (p : Parameters)

private theorem overlap_bulk_edge (E : Edge) (x : CollarProduct)
    (hx : 0 < x.1.1) (h : x.1.1 < rotLo) (hx' : x.2 ∈ interior Pants.core) :
    Agrees half x (p.face E) (along E.map bulk) := by
  apply (p.agree_cusped E hx hx').trans
  apply agree_nbhd
  filter_upwards [(continuous_fst.fst.tendsto x).eventually (Ioo_mem_nhds hx h)]
    with y hy R D using (edge_cusp E R D y hy).symm

private theorem overlap_bulk_corner (s : Sector) (z : CornerCoord)
    (hx : 0 < z.1.1) (hy : 0 < z.2.1) (hz : z ∈ box rotLo) :
    Agrees quad z (p.piece s.toricLabel) (along (sectorMap s) bulk) := by
  apply (p.cusp_corner s hx hy).trans
  apply agree_nbhd
  filter_upwards [
    (continuous_fst.fst.tendsto z).eventually (Ioo_mem_nhds hx (lt_of_abs_lt hz.1)),
    (continuous_snd.fst.tendsto z).eventually (Ioo_mem_nhds hy (lt_of_abs_lt hz.2))]
    with y hx hy R D using (sector_cusp s R D y hx hy).symm

/-! ## Glue -/

private theorem compatible_edge (E : Edge) (x : CollarProduct)
    (hx : x.1.1 = 0) (hx' : x.2 ∈ interior Pants.core) :
    ∀ᶠ y in 𝓝 (E.map x), y ∈ core →
      Agrees core y (p.formula (.edge E)) (p.formula (part y)) := by
  have hr : |x.1.1| < rotLo := by rw [hx, abs_zero]; exact rot_pos
  rw [← (E.chart (width_zero hx)).localDiffeomorphismAt.map_nhds_eq, eventually_map]
  filter_upwards [around_face hr,
    (continuous_snd.tendsto x).eventually (isOpen_interior.eventually_mem hx')]
    with y hy hy' hc
  have hw := hy.trans_le rot_width.le
  rcases ((E.hit hw).mp hc).1.eq_or_lt with he | he
  · rw [part_edge E he.symm hy']
  · rw [part_bulk ((E.open_hit hw).mpr ⟨he, hy'⟩)]
    exact (agree_chart (E.chart hw) (E.maps hw)).mpr
      (p.overlap_bulk_edge E y he (lt_of_abs_lt hy) hy')

private theorem compatible_tip (s : Sector) (z : CornerCoord) (hz : z.OnCore) :
    ∀ᶠ y in 𝓝 (sectorMap s z), y ∈ core →
      Agrees core y (p.formula (.tip s)) (p.formula (part y)) := by
  rw [← (localDiffeomorphismAt_sectorMap s (hz.mem_box width_pos)).map_nhds_eq, eventually_map]
  filter_upwards [around_box (hz.mem_box rot_pos)] with y hy hc
  have hw := CornerCoord.box_mono rot_width.le hy
  have hq := (sectorMap_mem_core s hw).mp hc
  rcases hq.1.eq_or_lt with hx | hx <;> rcases hq.2.eq_or_lt with he | he
  · rw [part_tip s ⟨hx.symm, he.symm⟩]
  · rw [part_first ((sectorMap_mem_firstSingle s _ hw).mpr ⟨rfl, hx.symm, he⟩)]
    exact p.overlap_first s hw hx.symm he (lt_of_abs_lt hy.2)
  · rw [part_second ((sectorMap_mem_secondSingle s _ hw).mpr ⟨rfl, he.symm, hx⟩)]
    exact p.overlap_second s hw he.symm hx (lt_of_abs_lt hy.1)
  · rw [part_bulk ((sectorMap_mem_interior s hw).mpr ⟨hx, he⟩)]
    exact (agree_chart (invLocalDiffeomorphismAt_sectorMap s hw) (sector_maps s hw)).mpr
      (p.overlap_bulk_corner s y hx he hy)

private theorem compatible :
    ∀ z ∈ core, ∀ᶠ y in 𝓝 z, y ∈ core →
      Agrees core y (p.formula (part z)) (p.formula (part y)) := by
  apply by_stratum
  · intro z hz
    filter_upwards [isOpen_interior.eventually_mem hz] with y hy _
    rw [part_bulk hz, part_bulk hy]
  · intro E x hx hx'
    rw [part_edge E hx hx']
    exact compatible_edge p E x hx hx'
  · intro s z hz
    rw [part_tip s hz]
    exact compatible_tip p s z hz

/-- Glue all the local recipes. -/
theorem build : ∃ w, Assembled p w := by
  obtain ⟨w, hw⟩ := glue isCompact_core (fun z => p.formula (part z)) p.compatible
  refine ⟨w, ?_, ?_, ?_⟩
  · intro z hz
    have h := hw z (interior_subset hz)
    rw [part_bulk hz] at h
    exact h
  · intro E x hx hx'
    have hxw := width_zero hx
    have h := hw _ ((E.hit hxw).mpr ⟨hx.ge, interior_subset hx'⟩)
    rw [part_edge E hx hx'] at h
    exact ((agree_chart (E.chart hxw) (E.maps hxw)).mp h.symm).symm
  · intro s z hz
    have hzw := hz.mem_box width_pos
    have h := hw _ ((sectorMap_mem_core s hzw).mpr ⟨hz.1.ge, hz.2.ge⟩)
    rw [part_tip s hz] at h
    exact ((agree_chart (invLocalDiffeomorphismAt_sectorMap s hzw) (sector_maps s hzw)).mp h.symm).symm

end Parameters

/-!
## The reserved band
-/

open ArcTorus (PreBand activeInterval xMap)

namespace Parameters

variable (p : Parameters)

theorem pitch_below_band {e : Seam} (he : e.deep = true) :
    ∀ᶠ R in atTop, p.pitch e R ^ (0.6 : ℝ) ≤ thin R (0.45*p.S) := by
  have h : 0.45*p.S < 0.6*p.S := by linarith [p.hS]
  filter_upwards [ToricCorner.eventually_mul_thin_lt h (3 ^ (0.6 : ℝ))] with R hr
  have eq : thin R p.S ^ (0.6 : ℝ) = thin R (0.6*p.S) := by
    rw [thin, thin, ← Real.exp_mul]
    congr 1
    ring
  rw [pitch, ite_eq_left he, Real.mul_rpow (by norm_num) (ToricCorner.thin_pos ..).le, eq]
  exact hr.le

/-- The active interval lies below any positive limiting momentum. -/
theorem band_below {a : ℝ} (ha : 0 < a) :
    ∀ᶠ R in atTop, ∀ t ∈ activeInterval p.S R, t < a :=
  (ToricCorner.eventually_thin (by linarith [p.hS] : 0 < 0.125*p.S) ha).mono
    fun _ h _ ht => ht.2.trans_lt h

end Parameters

theorem band_pos {S R x : ℝ} (hx : x ∈ activeInterval S R) : 0 < x :=
  (ToricCorner.thin_pos ..).trans_le hx.1

namespace Assembled

variable {p : Parameters} {w : CalibrationFamily BlockPoint} (hw : Assembled p w) {r : ℝ}
include hw

private theorem band_edge (E : Edge) (he : E.cut.deep = true) (hr : 0 < r) :
    ∀ᶠ R in atTop, ∀ x : CollarProduct, x.1.1 ∈ activeInterval p.S R →
      (∀ i, r ≤ Pants.depth i x.2) →
      Same x (along E.map w R) (fun _ => CollarSystem.cusped) := by
  -- Compact strip over transverse truncation
  let L := {y : Pants | ∀ i, r ≤ Pants.depth i y}
  have hL : L ⊆ interior Pants.core := fun y hy =>
    (Pants.interior_iff y).mpr (fun i => hr.trans_le (hy i))
  let K : Set CollarProduct := (Icc 0 1 ×ˢ univ) ×ˢ L
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).prod
    (Pants.isCompact_core.of_isClosed_subset
      (show IsClosed L from by
        unfold L
        rw [ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (Pants.continuous_depth i))
      (hL.trans interior_subset))
  have sub : K ⊆ half := fun _ hx => ⟨hx.1.1.1, interior_subset (hL hx.2)⟩
  have h : ∀ᶠ R in atTop, ∀ x ∈ K, x.1.1 ∈ activeInterval p.S R →
      Same x (along E.map w R) (fun _ => CollarSystem.cusped) := by
    refine global hK (p := fun R x => x.1.1 ∈ activeInterval p.S R →
      Same x (along E.map w R) (fun _ => CollarSystem.cusped)) ?_
    intro x hx
    rcases (sub hx).1.eq_or_lt with heq | hpos
    · have hn : near K x ≤ near half x :=
        prod_mono le_rfl (nhdsWithin_mono x sub)
      refine Eventually.filter_mono hn ?_
      filter_upwards [(hw.seamCompatibility E heq.symm (hL hx.2)).ev, p.face_cusped E (hL hx.2),
        time (p.pitch_below_band he)] with t hw hc hb hy
      exact hw.trans (hc (hb.trans hy.1))
    · obtain ⟨a, ha, hax⟩ := exists_between hpos
      filter_upwards [space ((continuous_fst.fst.tendsto x).eventually (lt_mem_nhds hax)),
        time (p.band_below ha)] with t ht hb hy
      exact False.elim ((not_lt_of_ge ht.le) (hb _ hy))
  filter_upwards [h, p.band_below zero_lt_one] with R h hb x hx hy
  exact h x ⟨⟨⟨(band_pos hx).le, (hb _ hx).le⟩, trivial⟩, hy⟩ hx

/-- The band reserved for surgery: x region, away from cuffs. -/
theorem band_face (hr : 0 < r) :
    ∀ᶠ R in atTop, ∀ b (x : CollarProduct), x.1.1 ∈ activeInterval p.S R →
      (∀ i, r ≤ Pants.depth i x.2) →
      Same x (along (xMap b) w R) (fun _ => CollarSystem.cusped) := by
  apply eventually_all.mpr
  intro b
  cases b
  · exact band_edge hw (.second ⟨false, 0⟩) rfl hr
  · exact band_edge hw (.first ⟨true, 0⟩) rfl hr

end Assembled

private theorem box_of_lt {r : ℝ} {z : CornerCoord} (hz : z ∈ quad)
    (hx : z.1.1 < r) (hy : z.2.1 < r) : z ∈ box r :=
  ⟨by simpa [abs_of_nonneg hz.1], by simpa [abs_of_nonneg hz.2]⟩

private theorem first_special : ∀ s : Sector,
    s.edge.block = false → s.edge.cuff ≠ 0 → s.cuff = 0 →
      s.toricLabel.x.pace = .special := by decide

private theorem second_special : ∀ s : Sector,
    s.edge.block = true → s.edge.cuff = 0 → s.cuff ≠ 0 →
      s.prev.ray.pace = .special := by decide

private theorem band_above {S R x : ℝ} (hS : 100 ≤ S) (hR : 0 < R)
    (hx : x ∈ activeInterval S R) :
    thin R (0.55*S) ≤ x :=
  (ToricCorner.thin_strictAnti hR (by linarith : 0.45*S < 0.55*S)).le.trans hx.1

/-- The exact pre-restoration formulas on the active band:
the seam formula handles any compact interior transverse region;
in corner charts, the two joins are special sectors, where the
diagonal plain formula covers the full band. -/
theorem Assembled.band {p : Parameters} {w : CalibrationFamily BlockPoint} (hw : Assembled p w) :
    ∀ᶠ R in atTop, PreBand p.S R (w R) := by
  obtain ⟨r, hr, _, hc⟩ := hw.covered
  obtain ⟨d, hd, hdr⟩ := exists_between (lt_min hr (by norm_num : (0 : ℝ) < 1/128))
  obtain ⟨hdr, hdu⟩ := lt_min_iff.mp hdr
  filter_upwards [hc, p.toric, eventually_gt_atTop 0, p.band_below hr,
    ToricCorner.eventually_thin zero_lt_one hd, hw.band_face hd]
    with R hc hf hR hb hd' face
  refine ⟨d, hd', hdu, face, ?_, ?_⟩
  · intro s z h i j hx hy
    have hz : z ∈ quad := ⟨hx.1, (band_pos hy).le⟩
    have hz' : z ∈ box r := box_of_lt hz (hx.2.trans_lt hdr) (hb _ hy)
    have hp := first_special s h i j
    have h0 := ToricCorner.Seam.amt_eq_zero (s.valid_toricLabel.x hp)
    have eq := toric_first hf s.valid_toricLabel hz (band_pos hy) h0
      (.inr ⟨hp, band_above p.hS hR hy⟩)
    rw [hp] at eq
    exact (hc s z hz' hz).trans eq
  · intro s z h i j hx hy
    have hz : z ∈ quad := ⟨(band_pos hx).le, hy.1⟩
    have hz' : z ∈ box r := box_of_lt hz (hb _ hx) (hy.2.trans_lt hdr)
    have hp := second_special s h i j
    have eq := toric_second hf s hz (band_pos hx)
      (.inr ⟨hp, band_above p.hS hR hx⟩)
    rw [hp] at eq
    exact (hc s z hz' hz).trans eq

end Yamabe.Surgery.BlockGeometry

end

end OAI
