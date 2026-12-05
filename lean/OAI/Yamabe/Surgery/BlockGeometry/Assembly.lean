module
public import OAI.Yamabe.Surgery.BlockGeometry.Compatibility
public import OAI.Yamabe.Surgery.ArcTorus.RestorationBand
import OAI.Yamabe.Surgery.BlockGeometry.Gluing
import OAI.Yamabe.Surgery.SectorEstimates.Toric
import OAI.Yamabe.Surgery.CalibrationAlmostKahlerPoint
import OAI.Yamabe.Surgery.HardyPoint.PointIdentities
import OAI.Yamabe.Surgery.CalibrationPullback
import OAI.Yamabe.Surgery.CalibrationTorsion
import OAI.Yamabe.Surgery.BlockPoint.Area
import OAI.Yamabe.Surgery.HardyPoint.Bounds
import OAI.Yamabe.Surgery.CoframeRegularity
import OAI.Yamabe.Surgery.CoframeBounds
import OAI.Yamabe.Surgery.ProductGeometry.CollarCompatibility
import OAI.Yamabe.Surgery.ToricCorner.Existence
import OAI.Yamabe.Surgery.BlockPoint.SeamStep
import OAI.Yamabe.Manifolds.TorusDifferential
import OAI.Yamabe.Manifolds.Differentiate.Rules

namespace OAI

noncomputable section
namespace Yamabe.Surgery.BlockGeometry

open Set Filter Topology
open Manifolds hiding pullForm
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

open BlockPoint ProductGeometry
open Klein (width)
open CornerCoord (box)
open SignedCalibration (pullFamily)
open ArcTorus (PreBand)

/-- Choose a slowly shrinking overlap cutoff, keeping an eventual existence
result known individually for each fixed cutoff. -/
theorem shrink {p : ℝ → ℝ → Prop}
    (hp : ∀ d : ℝ, 0 < d → ∀ᶠ R in atTop, p R d) :
    ∃ d : ℝ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, p R (d R) := by
  let s (R : ℝ) := {d : ℝ | 0 < d ∧ p R d}
  have hs (R : ℝ) : BddBelow (s R) := ⟨0, fun _ h => h.1.le⟩
  have h : ∀ᶠ R in atTop, ∃ d ∈ s R, d < sInf (s R) + R⁻¹ := by
    filter_upwards [hp 1 one_pos, eventually_gt_atTop 0] with R h hR
    exact exists_lt_of_csInf_lt ⟨1, one_pos, h⟩ (lt_add_of_pos_right _ (by positivity))
  obtain ⟨d, hd⟩ := h.choice
  refine ⟨d, tendsto_order.2 ⟨fun _ ha => hd.mono fun _ h => ha.trans h.1.1,
    fun b hb => ?_⟩, hd.mono fun R h => h.1.2⟩
  have hb' := half_pos hb
  filter_upwards [hd, hp _ hb', eventually_ge_atTop (b/2)⁻¹] with R hd hp hR
  exact hd.2.trans_le ((add_le_add (csInf_le (hs R) ⟨hb', hp⟩)
      ((inv_anti₀ (by positivity) hR).trans_eq (inv_inv _))).trans_eq (add_halves _))

section

/-!
## Transition across the first edge, in corner coordinates
-/

section

open ToricCorner (momentum momentumComponent angularComponent)
open scoped Matrix

private theorem smooth_crossed (s : Sector) : Smooth ⊤ (crossed s) := by
  unfold crossed Sector.turn; dsimp [Prod.swap]
  jet

private theorem diff_crossed (s : Sector) (z : CornerCoord) (v : TangentFiber CornerCoord) :
    diff (crossed s) z v =
      ((-v.1.1, -(s.edge.sign : ℝ) * (v.1.2 + (s.edge.twist s.cuff : ℝ) * v.2.2)),
       (v.2.1 - s.edge.twist s.cuff * v.1.1, s.edge.sign * v.2.2)) := by
  unfold crossed Sector.turn; dsimp [Prod.swap]
  dy
  simp
  all_goals ring

private theorem affine_crossed (s : Sector) :
    Affine s.ray.seam.bend.cross s.edge.sign (crossed s) where
  unit := s.edge.sign_cases
  det := by simp
  smooth := smooth_crossed s
  pos z := by
    ext i; fin_cases i <;> simp [crossed, Sector.turn, momentum]
    all_goals ring
  radial z v := by
    ext i; fin_cases i <;> simp [diff_crossed, momentumComponent]
    all_goals ring
  angle z v := by
    ext i; fin_cases i <;>
      simp [diff_crossed, angularComponent, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ToricCorner.Bend.cross]
    all_goals ring

end

/-!
## Seam compatibility of the assembled geometry

We extract this using compactness at the limiting first face, applying the
toric fit near corners and thick seam fit elsewhere.
-/

def Fit (w : CalibrationFamily BlockPoint) (R : ℝ) (e : Seam) (x : BlockPoint) : Prop :=
  Same x (pullFamily (step e) (w R)) (markSign e.sign (w R))

namespace Assembled

variable {p : Parameters} {w : CalibrationFamily BlockPoint} (hw : Assembled p w)

private def onEdge : Set CollarProduct := {x | x.1.1 = 0 ∧ x.2 ∈ interior Pants.core}

private theorem edge_half : onEdge ⊆ half :=
  fun _ h => ⟨h.1.ge, interior_subset h.2⟩

private theorem edge_fit (p : Parameters) (e : Seam) {x : CollarProduct} (hx : x ∈ onEdge) :
    ∀ᶠ t in near onEdge x,
      Same t.2 (pullFamily (seam e) (p.face (.second e.dst) t.1))
        (markSign e.sign (p.face (.first e) t.1)) := by
  filter_upwards [p.change_pitch e (p.collars.fits e hx.1 hx.2), here] with t h ht
  unfold Parameters.face
  rw [Parameters.panels, Parameters.panels, Edge.cut, Edge.cut, Seam.source_dst]
  exact Eventually.mono (h ht.1) fun _ h _ => h

include hw in
private theorem seamCompatibility_fit (e : Seam) {x : CollarProduct} (hx : x ∈ onEdge) :
    ∀ᶠ t in near (firstFace e) (firstMap e x), Fit w t.1 e t.2 := by
  have hxw := width_zero hx.1
  have emap {y : CollarProduct} (hy : y ∈ onEdge) :
      SmoothAt ⊤ (seam e) y ∧ seam e y ∈ onEdge :=
    ⟨(invLocalDiffeomorphismAt_seam e hy.1).smoothAt, by rw [seam_fst, hy.1, neg_zero],
      (seam_mem_interior e hy.1).mpr hy.2⟩
  have ht := hw.seamCompatibility (.second e.dst) (emap hx).2.1 (emap hx).2.2
  refine via (K := onEdge) (localDiffeomorphismAt_firstMap e hxw).map_nhds_eq ?_ ?_
  · filter_upwards [around_face hxw,
      (continuous_snd.tendsto x).eventually (isOpen_interior.eventually_mem hx.2)] with y hy hy' he
    exact ⟨((firstMap_mem_firstFace_iff e e hy).mp he).2.1, hy'⟩
  have hn : near onEdge x ≤ near half x :=
    prod_mono le_rfl (nhdsWithin_mono _ edge_half)
  have hm : ∀ᶠ y in 𝓝 x, y ∈ onEdge → seam e y ∈ half :=
    .of_forall fun _ hy => edge_half (emap hy).2
  filter_upwards [edge_fit p e hx,
    (hw.seamCompatibility (.first e) hx.1 hx.2).ev.filter_mono hn,
    on_map (emap hx).1.continuousAt hm ht.ev, here] with ⟨R, y⟩ fit hu hv hy
  have hc := invLocalDiffeomorphismAt_firstMap e (width_zero hy.1)
  have hmap := emap hy
  have hface : firstMap e y ∈ firstFace e :=
    firstMap_mem_firstFace e hy.1 (interior_subset hy.2)
  exact fit_via hc.localDiffeomorphismAt hmap.1
    (localDiffeomorphismAt_secondMap e.dst (width_zero hmap.2.1)).smoothAt (invLocalDiffeomorphismAt_step hface).smoothAt
    (hc.left.mono fun _ h => congrArg (secondMap e.dst ∘ seam e) h) hu hv fit

private def onEdge2 : Set CornerCoord := {z | z.1.1 = 0 ∧ 0 ≤ z.2.1}

private theorem edge_quad : onEdge2 ⊆ quad := fun _ h => ⟨h.1.ge, h.2⟩

include hw in
private theorem cornerCompatibility_fit (s : Sector) {z : CornerCoord} (hz : z.OnCore) :
    ∀ᶠ t in near (firstFace s.edge) (sectorMap s z), Fit w t.1 s.edge t.2 := by
  have hwid := hz.mem_box width_pos
  refine via (K := onEdge2) (localDiffeomorphismAt_sectorMap s hwid).map_nhds_eq ?_ ?_
  · filter_upwards [around_box hwid] with y hy h
    exact ((sectorMap_mem_firstFace s _ hy).mp h).2
  have ht : (s.turn z).OnCore := by
    simp [Sector.turn, CornerCoord.OnCore, hz.1, hz.2]
  have hm : ∀ᶠ y in 𝓝 z, y ∈ onEdge2 → s.turn y ∈ quad :=
    .of_forall fun _ hy => swap_quad (crossed_quad s hy.1 hy.2)
  have hn : near onEdge2 z ≤ near quad z :=
    prod_mono le_rfl (nhdsWithin_mono _ edge_quad)
  have sa (y) : SmoothAt ⊤ s.turn y :=
    LocalDiffeomorphismAt.swap.smoothAt.comp ((affine_crossed s).smooth y)
  have tip : step s.edge ∘ sectorMap s =ᶠ[𝓝 z] sectorMap s.next ∘ s.turn :=
    step_sectorMap s hz.1 (by rw [hz.2]; norm_num [Seam.rotLo])
  filter_upwards [
    (hw.cornerCompatibility s hz).ev.filter_mono hn,
    on_map (sa z).continuousAt hm (hw.cornerCompatibility s.next ht).ev,
    space (around_box hwid),
    space ((sa z).continuousAt.eventually (around_box (ht.mem_box width_pos))),
    space tip.eventuallyEq_nhds, time p.toric, here
  ] with ⟨R, y⟩ hu hv hy hyt sq spec he
  have hface : sectorMap s y ∈ firstFace s.edge :=
    (sectorMap_mem_firstFace s _ hy).mpr ⟨rfl, he⟩
  exact fit_via (localDiffeomorphismAt_sectorMap s hy) (sa y) (localDiffeomorphismAt_sectorMap s.next hyt).smoothAt
    (invLocalDiffeomorphismAt_step hface).smoothAt sq hu hv (toric_turn spec s (affine_crossed s) he.1 he.2)

include hw in
/-- Agreement up to sign across seams, as ambient germs. -/
theorem fits :
    ∀ᶠ R in atTop, ∀ e, ∀ x ∈ firstFace e, Fit w R e x := by
  refine eventually_all.mpr fun e =>
    global (isCompact_firstFace e) (p := fun R => Fit w R e) ?_
  rintro _ ⟨⟨c, y⟩, ⟨hc, hy⟩, rfl⟩
  by_cases hi : y ∈ interior Pants.core
  · exact seamCompatibility_fit hw e ⟨hc, hi⟩
  · have hf : y ∈ frontier Pants.core := by
      rw [Pants.isClosed_core.frontier_eq]
      exact ⟨hy, hi⟩
    rw [Pants.frontier_iff_cuff] at hf
    obtain ⟨i, a, rfl⟩ := hf
    exact cornerCompatibility_fit hw ⟨e, i⟩ (z := (c, (0, a))) ⟨hc, rfl⟩

end Assembled

/-!
## Transferring estimates to raw blocks

Everything but the Hardy estimate is invariant under coordinate changes:
we use product coordinates on block interiors, edge and sector coordinates
on the thinner strata and their neighborhoods. For Hardy we have specific
chart transfer theorems.
-/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Small weighted torsion as measured on test vectors gives an
Twisted almost Kähler bound (in particular the P bound). -/
private theorem tiny_bound {w : SignedCalibration E} {μ A B c C : ℝ}
    (rep : w.Representable) (ha : 1 ≤ A) (hb : A ≤ B)
    (q : w.weight ∈ Icc A⁻¹ A)
    (slope : UnitBallBound w.metric c w.logDerivative)
    (tiny : ∀ n ∈ w.phaseClass, UnitBallBound w.metric μ n.2)
    (hm : μ ≤ 0.4) (hc : 1 + 12 * c ≤ C) :
    w.Bound B C ∧ w.torsion.norm ≤ 2 * μ := by
  have hnorm : w.torsion.norm ≤ 2 * μ := by
    obtain ⟨e, f, a, l, n, rfl⟩ := rep
    exact SignedCalibration.torsion_norm_le rfl (tiny _ (phaseOrbit_self _ _))
  refine ⟨?_, hnorm⟩
  apply SignedCalibration.Bound.mono _ (zero_lt_one.trans_le ha) hb hc
  exact ⟨q, (rep.τ_bare_le slope).trans (by linarith), by linarith,
    w.torsion_p_le_norm.trans (by linarith)⟩

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E] [RegularModel X ⊤]

private theorem chart_at {w : BlockFamily} {u : CalibrationField X} {x : X} {B C D : ℝ}
    {φ : X → BlockPoint}
    (la : LocalDiffeomorphismAt ⊤ φ x) (same : Same x (pullFamily φ w) u)
    (reg : SignedCalibration.RegularAt u D x)
    (ar : (u D x).area = (area (φ x)).pull (diff φ x))
    (bound : (u D x).Bound B C)
    (hardy : (w D (φ x)).metric.pull (diff φ x) = (u D x).metric →
      HardyPoint C (φ x) (w D (φ x)).metric) :
    BoundsAt B C w D (φ x) ∧ (w D (φ x)).torsion = (u D x).torsion := by
  have inv := invertible_diff la
  refine ⟨⟨(SignedCalibration.regular_pullFamily_iff la).mp (reg.congr (same.joint D)), ?_, ?_,
    hardy (congrArg SignedCalibration.metric (same.eq D))⟩, ?_⟩
  · have he : (w D (φ x)).area.pull (diff φ x) = _ :=
      (congrArg SignedCalibration.area (same.eq D)).trans ar
    ext v
    choose t ht using fun i => inv.surjective (v i)
    rw [← funext ht]
    exact DFunLike.congr_fun he t
  · rw [← same.eq D] at bound
    exact (SignedCalibration.bound_pull inv _).mp bound
  · rw [← same.eq D]
    exact (SignedCalibration.torsion_pull inv _).symm

end

/-- Side estimate at a single point. -/
private theorem side_at {μ A B c D : ℝ}
    (ha : 1 ≤ A) (hb : A ≤ B) (hm : μ ≤ 0.4) (hc : 1 ≤ c)
    {E : Edge} {x : CollarProduct} {w : BlockFamily} {v : CollarSystem.Sewn}
    (hx : |x.1.1| < width) (hy : x.2 ∈ Pants.core)
    (same : Same x (pullFamily E.map w) (fun _ => v))
    (good : CollarSystem.CalibrationBoundsAt v x A c μ) :
    BoundsAt B (1000*c) w D (E.map x) ∧ (w D (E.map x)).torsion.norm ≤ 2 * μ := by
  obtain ⟨bound, norm⟩ := tiny_bound (C := 1000*c) (good.reg D).rep ha hb
    ⟨good.qlo, good.qhi⟩ good.slope good.tiny hm (by linarith)
  refine (chart_at (E.chart hx).localDiffeomorphismAt same (good.reg D) (good.area.trans ?_)
    bound ?_).imp_right (fun he => by rw [he]; exact norm)
  · cases E
    · exact (area_pull_firstMap _ hx).symm
    · exact (area_pull_secondMap _ hx).symm
  · intro he
    have hc' : 0 ≤ c := by linarith
    cases E
    · exact HardyPoint.via_firstMap hc' hx hy he good.normal good.transverse
    · exact HardyPoint.via_secondMap hc' hx hy he good.normal good.transverse

/-- Corner estimate at a single point. -/
private theorem corner_at {p : Parameters} {B R D : ℝ}
    (hb : 40000 * p.C ≤ B) {s : Sector} {z : CornerCoord} {w : BlockFamily}
    (hz : z ∈ box width) (hq : z ∈ quad)
    (hf : ToricCorner.SectorConditions p.C p.S R p.ε (p.δ R) (p.f R))
    (same : Same z (pullFamily (sectorMap s) w) (p.piece s.toricLabel R)) :
    BoundsAt B (40000 * p.C) w D (sectorMap s z) ∧
      (w D (sectorMap s z)).torsion = (p.piece s.toricLabel R D z).torsion := by
  have hc := p.hC
  have ha := s.valid_toricLabel
  refine chart_at (localDiffeomorphismAt_sectorMap s hz) same (toric_regular hf ha hq D)
    ((toric_area hf ha hq D).trans (area_pull_sectorMap s hz.1 hz.2).symm)
    ((toric_bound hf ha hq D hc).mono (by linarith) hb le_rfl) ?_
  intro he
  have small {x : ℝ} (hx : |x| < width) : x ≤ 1 :=
    (lt_of_le_of_lt (le_abs_self _) hx).le.trans (by norm_num [width])
  exact (HardyPoint.via_sectorMap (by linarith) hz.1 hz.2 he
    (toric_cost_fst hf ha hq D hc (small hz.1))
    (toric_cost_snd hf ha hq D hc (small hz.2))).mono (by linarith)

/-- Uniform estimates at all points using the bulk recipe. -/
def BulkBound (B : ℝ) : Prop :=
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (x : BlockPoint) (w : BlockFamily) (R D : ℝ), x ∈ interior core →
    Same x w (bulk R) →
    BoundsAt B C w D x ∧ (w D x).torsion.norm ≤ 0

private theorem inside_estimate :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, A ≤ B → BulkBound B := by
  obtain ⟨c, hc, bounds⟩ := pantsStatic_bounds
  have pos : 0 < c := by linarith
  have ha := one_le_mul_of_one_le_of_one_le hc hc
  refine ⟨c*c, ha, fun B hb => ⟨25*c, by linarith, ?_⟩⟩
  intro x w R D hx same
  rw [BlockPoint.mem_interior, Pants.interior_boundary, Pants.interior_boundary] at hx
  obtain ⟨lo, hi, sl, gm⟩ := bounds _ hx.1
  obtain ⟨lo', hi', sl', gm'⟩ := bounds _ hx.2
  have reg : SignedCalibration.RegularAt (bulk R) D x := by
    have h := SurfaceCalibration.RegularAt.prod (x := x.coordinates)
      (pantsStatic_regular D hx.1) (pantsStatic_regular D hx.2)
    refine (h.pullFamily (smooth_coordinates x)).congr (Eventually.of_forall fun z => ?_)
    rw [pullFamily, SignedCalibration.pullField, diff_coordinates]
    exact (SignedCalibration.pull_id _).symm
  have weight : (bulk R D x).weight ∈ Icc (c*c)⁻¹ (c*c) := by
    have nn : 0 ≤ c⁻¹ := by positivity
    exact ⟨(mul_inv c c).le.trans (mul_le_mul lo lo' nn (nn.trans lo)),
      mul_le_mul hi hi' (nn.trans lo') pos.le⟩
  have slope := SurfaceCalibration.testBound_l_prod (pantsStatic_rep _) (pantsStatic_rep _) sl sl'
  have tiny : ∀ n ∈ (bulk R D x).phaseClass, UnitBallBound (bulk R D x).metric 0 n.2 := by
    intro n hn
    rw [SurfaceCalibration.Flat.prod (pantsStatic_flat x.coordinates.1) (pantsStatic_flat x.coordinates.2) n hn]
    exact UnitBallBound.zero
  obtain ⟨bound, norm⟩ := tiny_bound (C := 25*c) reg.rep ha hb weight slope tiny
    (by norm_num) (by linarith)
  refine ⟨⟨reg.congr (same.joint D), ?_, ?_, ?_⟩, ?_⟩
  all_goals rw [same.eq D]
  · rw [bulk, SurfaceCalibration.area_prod, pantsStatic_area hx.1, pantsStatic_area hx.2, area_eq]
  · exact bound
  · refine HardyPoint.mono (C := c) ?_ (by linarith)
    rw [bulk, SurfaceCalibration.g_prod]
    constructor
    · intro v
      simpa [Gram.cross, Gram.pull] using gm v
    · intro v
      simpa [Gram.cross, Gram.pull] using gm' v
  · simpa using norm

/-!
## Uniform estimates

Given transfer lemmas, take the estimates from the corner, seam and limiting
bulk constructions into the glued recipe. We have one global weight bound,
but can allow the secondary bounds to be local on standard charts; we use
compactness for those.
-/

/-- Estimates, including ramp alternative. -/
def Control (p : Parameters) (w : CalibrationFamily BlockPoint) (B η C R : ℝ) (x : BlockPoint) :
    Prop :=
  ∀ D, BoundsAt B C (w R) D x ∧
    ((w R D x).torsion.norm ≤ η ∨ SectorBounds C p.S R D (fun y => (w R D y).metric) x)

theorem Control.mono {p : Parameters} {w : CalibrationFamily BlockPoint} {B η C C' R : ℝ}
    {x : BlockPoint}
    (h : Control p w B η C R x) (hc : C ≤ C') : Control p w B η C' R x := by
  intro D
  obtain ⟨⟨hr, ha, hb, hh⟩, hd⟩ := h D
  exact ⟨⟨hr, ha, hb.mono_right hc, hh.mono hc⟩, hd.imp_right (fun h => h.mono hc)⟩

namespace Assembled

variable {p : Parameters} {w : CalibrationFamily BlockPoint} (hw : Assembled p w)
variable {B η : ℝ}
include hw

private theorem seamCompatibility_control (hb : p.collars.B ≤ B) (he : 0 < η)
    (E : Edge) (x : CollarProduct) (hx : x.1.1 = 0) (hx' : x.2 ∈ interior Pants.core) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in near core (E.map x), Control p w B η C t.1 t.2 := by
  let μ := min (η/2) 0.4
  have hm : 0 < μ := by unfold μ; positivity
  have hμ : 2 * μ ≤ η := by linarith [show μ ≤ η/2 from min_le_left ..]
  obtain ⟨c, hc, h⟩ := (p.panels_ok E).good hx hx' hm
  refine ⟨1000*c, by linarith, ?_⟩
  have hxw := width_zero hx
  apply via (E.chart hxw).localDiffeomorphismAt.map_nhds_eq ((E.maps hxw).mono fun _ => Iff.mp)
  filter_upwards [p.change_pitch E.cut h, (hw.seamCompatibility E hx hx').ev,
    space (around_face hxw), here] with ⟨R, y⟩ good same hy hh D
  obtain ⟨at_y, norm⟩ :=
    side_at (D := D) p.collars.hB hb (min_le_right ..) hc hy hh.2 same good
  exact ⟨at_y, .inl (norm.trans hμ)⟩

private theorem cornerCompatibility_control (hb : 40000 * p.C ≤ B) (he : 20000 * p.ε ≤ η)
    (s : Sector) (z : CornerCoord) (hz : z.OnCore) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in near core (sectorMap s z), Control p w B η C t.1 t.2 := by
  obtain ⟨r, rpos, hr, cov⟩ := hw.covered
  refine ⟨40000*p.C, by linarith [p.hC], ?_⟩
  have hzw := hz.mem_box width_pos
  apply via (localDiffeomorphismAt_sectorMap s hzw).map_nhds_eq ((sector_maps s hzw).mono fun _ => Iff.mp)
  filter_upwards [space (around_box (hz.mem_box rpos)),
    time cov, time p.toric,
    time (ToricCorner.eventually_mul_thin (by norm_num : (0 : ℝ) < 0.9) 2 rpos), here]
    with ⟨R, y⟩ hy hc hf ht hq D
  obtain ⟨ha, eq⟩ :=
    corner_at (p := p) (D := D) hb (CornerCoord.box_mono hr hy) hq hf (hc s y hy hq)
  refine ⟨ha, ?_⟩
  have alt := SectorEstimates.of_toric (g := fun x => (w R D x).metric) (D := D) hf p.hC hr ht he s
    (fun y hy hq => congrArg SignedCalibration.metric ((hc s y hy hq).eq D)) hy hq
  change (w R D (sectorMap s y)).torsion.norm ≤ η ∨ _
  rw [eq]
  exact alt.imp_right (fun h => h.mono (by linarith [p.hC]))

theorem estimates (hi : BulkBound B) (hs : p.collars.B ≤ B)
    (hc : 40000 * p.C ≤ B) (he : 0 < η) (ht : 20000 * p.ε ≤ η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R in atTop, ∀ x ∈ core, Control p w B η C R x := by
  apply global_bound isCompact_core (p := Control p w B η) (fun _ h hx => hx.mono h)
  apply by_stratum
  · intro z hz
    obtain ⟨C, hC, inside⟩ := hi
    refine ⟨C, hC, ?_⟩
    filter_upwards [space (isOpen_interior.eventually_mem hz), (hw.inside hz).ev]
      with ⟨R, x⟩ hx same D
    exact (inside x (w R) R D hx same).imp_right (fun h => .inl (h.trans he.le))
  · exact seamCompatibility_control hw hs he
  · exact cornerCompatibility_control hw hc ht

end Assembled

/-!
## Completing the package
-/

def Result (B η S : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ radius : ℝ, 0 < radius ∧
    ∀ᶠ R in atTop, ∃ w : BlockFamily, UniformBounds B C η S R radius w ∧ PreBand S R w

/-- Any compatible choices give the block package. -/
theorem Parameters.finish (p : Parameters)
    {B η : ℝ} (hi : BulkBound B) (hs : p.collars.B ≤ B)
    (hc : 40000 * p.C ≤ B) (he : 0 < η) (ht : 20000 * p.ε ≤ η) :
    Result B η p.S := by
  obtain ⟨w, hw⟩ := p.build
  obtain ⟨C, hC, est⟩ := hw.estimates hi hs hc he ht
  obtain ⟨r, hr, _, cov⟩ := hw.covered
  refine ⟨C, hC, r, hr, ?_⟩
  filter_upwards [est, hw.fits, hw.band, cov, p.toric] with R est fit band cov hf
  refine ⟨w R, ⟨?_, ?_, ?_, ?_⟩, band⟩
  · exact fun D {x} hx => (est x hx D).1
  · exact fun D {x} hx => (est x hx D).2
  · exact fun {e x} hx => fit e x hx
  · intro D s z hs hx hy
    have hz : z ∈ box r :=
      ⟨by rw [abs_of_nonneg hx.1]; exact hx.2, by rw [abs_of_nonneg hy.1]; exact hy.2⟩
    exact ((cov s z hz ⟨hx.1, hy.1⟩).eq D).trans (p.exceptional hf hs D ⟨hx.1, hy.1⟩)

end

/-- Choose the constants. The toric overlap cutoff can be taken to shrink
since it only appears in a hypothesis with individual R thresholds. -/
public theorem block_construction : ∃ B : ℝ, 1 ≤ B ∧ ∀ η : ℝ, 0 < η →
    ∀ S : ℝ, 100 ≤ S →
    ∃ C : ℝ, 1 ≤ C ∧ ∃ radius : ℝ, 0 < radius ∧
      ∀ᶠ R in atTop, ∃ w : BlockFamily, UniformBounds B C η S R radius w ∧ ArcTorus.PreBand S R w := by
  obtain ⟨A, hA, inside⟩ := inside_estimate
  obtain ⟨loom⟩ := CollarSystem.Estimates.exists_system
  obtain ⟨c, hc, tor⟩ := ToricCorner.toric_construction
  let B := max A (max loom.B (40000 * c))
  have hb : A ≤ B := le_max_left ..
  refine ⟨B, hA.trans hb, ?_⟩
  intro η he S hS
  let ε := η / 20000
  have hep : 0 < ε := by unfold ε; positivity
  obtain ⟨δ, shrink, tor⟩ := shrink (p := fun R d => ∃ f, ToricCorner.SectorConditions c S R ε d f)
    (fun d hd => tor S ε d hS hep hd)
  obtain ⟨f, hf⟩ := tor.choice
  let p : Parameters := ⟨loom, c, hc, S, hS, ε, δ, shrink, f, hf⟩
  exact p.finish (inside _ hb) ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..)) he
    (by change 20000 * (η / 20000) ≤ η; linarith)

end Yamabe.Surgery.BlockGeometry

end

end OAI
