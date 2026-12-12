module

public import OAI.Yamabe.LowerBound.Block.AdaptedCharts
public import OAI.Yamabe.Surgery.ArcTorus.TubeData
public import OAI.Yamabe.Surgery.CornerFrames
import OAI.Yamabe.MetricCollapse.VerticalCoordinates
import OAI.Yamabe.LowerBound.CornerProjection
import OAI.Yamabe.Surgery.ArcTorus.Tube
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.BlockPoint.SeamStep
import OAI.Yamabe.Manifolds.TorusBasic

/-!
Lift the charts of the block quotient to charts on the sheets meeting the collar.
-/

namespace OAI

namespace Yamabe.LowerBound.Block

open Set Filter Topology Manifolds Surgery MetricCollapse BlockPoint
open scoped Yamabe.NormedInstances

local notation "Plane" => (ℝ × ℝ)

private noncomputable def projectAngle (x : Plane) : ℝ × UnitAddCircle := (x.1, x.2)

private theorem localDiffeomorphismAt_projectAngle (z : Plane) :
    LocalDiffeomorphismAt ⊤ projectAngle z :=
  LocalDiffeomorphismAt.id.prodMap (localDiffeomorphismAt_coe_circle z.2)

private theorem vertical_swap {V W : Submodule ℝ Plane} {x : CornerCoordinates} :
    VerticalChange (V.prod W) (W.prod V) Prod.swap x :=
  VerticalChange.of_linear LocalDiffeomorphismAt.swap (ContinuousLinearEquiv.prodComm ℝ Plane Plane)
    (image_swap_prod (V : Set Plane) (W : Set Plane)) (.of_forall fun _ _ => rfl)

/-!
## SeamChart seams

Use product charts adapted to the seam, with the cuff angle as vertical
direction. They are adapted because on the single stratum the transverse
pants factor is at positive depth and we only have to test with depth parameter
zero.

Across the seam, the transition germ takes the cuff circles to cuff circles
and preserves or reverses their angular increments. We use this equivariance
to lift the charts across, controlling both sheets over a seam point.
-/

namespace SeamChart

local notation "V" => (angularSubspace.prod ⊥ : Submodule ℝ CornerCoordinates)

variable {ρ : ℝ} {e : Seam} {x : CornerCoordinates} {f : Plane → Pants}

/-- Parametrize a seam neighborhood in cuff × transverse coordinates. -/
private noncomputable def patch (f : Plane → Pants) (x : CornerCoordinates) : CollarProduct :=
  (projectAngle x.1, f x.2)

private theorem localDiffeomorphismAt_patch (hf : LocalDiffeomorphismAt ⊤ f x.2) :
    LocalDiffeomorphismAt ⊤ (patch f) x :=
  (localDiffeomorphismAt_projectAngle x.1).prodMap hf

private theorem exists_patch (t : CollarProduct) :
    ∃ x f, patch f x = t ∧ LocalDiffeomorphismAt ⊤ f x.2 := by
  obtain ⟨z, hz, ht⟩ := Pants.mem_panel_pick t.2
  refine ⟨((t.1.1, circleLog t.1.2), z), _, ?_, Pants.localDiffeomorphismAt_panel t.2.pick hz⟩
  exact Prod.ext (Prod.ext rfl (coe_circleLog _)) ht

private noncomputable def rotate (t : CollarProduct) (v : CornerCoordinates) : CollarProduct :=
  ((t.1.1, t.1.2 + v.1.2), t.2)

private theorem patch_rotate (f : Plane → Pants) (x : CornerCoordinates) {v : CornerCoordinates}
    (hv : v ∈ V) :
    patch f (x + v) = rotate (patch f x) v := by
  simp only [Submodule.mem_prod, mem_angularSubspace, Submodule.mem_bot] at hv
  simp [projectAngle, patch, rotate, hv]

private theorem seam_rotate (e : Seam) (t : CollarProduct) (v : CornerCoordinates) :
    seam e (rotate t v) = rotate (seam e t) ((-e.sign) • v) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change (-e.sign) • ((t.1.2 + ↑v.1.2) + e.alpha t.2) =
    (-e.sign) • (t.1.2 + e.alpha t.2) + ↑((-e.sign) • v.1.2)
  rw [AddCircle.coe_zsmul, ← smul_add, add_right_comm t.1.2]

/-- The seam transition can be expressed in our coordinates by a
map satisfying `VerticalChange` (i.e., it's a chart change of the right kind). -/
private theorem seam_change (hf : LocalDiffeomorphismAt ⊤ f x.2) (hx : x.1.1 = 0) (e : Seam) :
    ∃ h : CornerCoordinates → CornerCoordinates, ∃ g,
      VerticalChange V V h x ∧ patch g ∘ h =ᶠ[𝓝 x] seam e ∘ patch f ∧ LocalDiffeomorphismAt ⊤ g (h x).2 := by
  obtain ⟨y, g, eq, hg⟩ := exists_patch (seam e (patch f x))
  have hf' : LocalDiffeomorphismAt ⊤ (seam e ∘ patch f) x :=
    (invLocalDiffeomorphismAt_seam e hx).localDiffeomorphismAt.comp (localDiffeomorphismAt_patch hf)
  have hf'' : Tendsto (seam e ∘ patch f) (𝓝 x) (𝓝 (patch g y)) := by
    rw [eq]
    exact hf'.continuousAt
  -- Lift locally to h via the target chart.
  obtain ⟨k, hk⟩ := localDiffeomorphismAt_patch hg
  let h := k ∘ seam e ∘ patch f
  have hla : LocalDiffeomorphismAt ⊤ h x := hk.symm.localDiffeomorphismAt.comp_of_eq hf' eq.symm
  have he : patch g ∘ h =ᶠ[𝓝 x] seam e ∘ patch f := hf''.eventually hk.right
  have h0 : h x = y := (congrArg k eq.symm).trans hk.eq
  refine ⟨h, g, ?_, he, h0 ▸ hg⟩
  -- Check vertical translation compatibility for h. A vertical
  -- increment provides a candidate on the target side.
  let a := -e.sign
  refine VerticalChange.of_increment hla rfl (fun v => a • v) ?_
  have ht : Tendsto (fun z : CornerCoordinates × CornerCoordinates => h z.1 + a • z.2) (𝓝 (x, 0)) (𝓝 y) := by
    have h₁ : Tendsto (fun z : CornerCoordinates × CornerCoordinates => h z.1) (𝓝 (x, 0)) (𝓝 (h x)) :=
      hla.continuousAt.tendsto.comp continuousAt_fst
    simpa [h0] using h₁.add (continuousAt_snd.tendsto.const_smul a)
  -- Apply the local inverse to the equivariance formula for the parametrizations.
  filter_upwards [ht.eventually hk.left, continuousAt_fst.eventually he] with z hz hz' hv
  have ha : a • z.2 ∈ V := zsmul_mem hv a
  refine ⟨?_, ha⟩
  change patch g (h z.1) = seam e (patch f z.1) at hz'
  change k (seam e (patch f _)) = _
  rw [patch_rotate _ _ hv, seam_rotate, ← hz', ← patch_rotate _ _ ha]
  exact hz

private theorem width (hx : x.1.1 = 0) : |x.1.1| < Klein.width := by
  simpa [hx] using Klein.width_pos

private theorem adaptedChart (hr : 0 < ρ) (e : Seam) (hf : LocalDiffeomorphismAt ⊤ f x.2)
    (hx : x.1.1 = 0)
    (hi : f x.2 ∈ interior Pants.core) :
    AdaptedChart ρ 0 V (firstMap e ∘ patch f) x ∧
    AdaptedChart ρ 0 V (secondMap e ∘ patch f) x := by
  have h₁ {P} : AdaptedFactor ρ 0 P angularSubspace (Pants.cuffL e.cuff) x.1 :=
    .collar _ (width hx) (hx ▸ hr)
  have h₂ {P} : AdaptedFactor ρ 0 P ⊥ f x.2 := by
    refine .chart hf (.inl ?_)
    rw [mul_zero]
    exact (Pants.interior_boundary _).mp hi
  exact ⟨AdaptedChart.prod e.block h₁ h₂,
    (AdaptedChart.prod e.block (x := x.swap) h₂ h₁).comp vertical_swap⟩

private theorem hasAdaptedLifts (hr : 0 < ρ) (e : Seam) (hf : LocalDiffeomorphismAt ⊤ f x.2)
    (hx : x.1.1 = 0)
    (hi : f x.2 ∈ interior Pants.core) :
    HasAdaptedLifts ρ 0 (blockMap ∘ firstMap e ∘ patch f) V x := by
  have hs : firstMap e (patch f x) ∈ firstSingle e :=
    firstMap_mem_firstSingle _ hx hi
  have hface := firstSingle_subset e hs
  have hl := (localDiffeomorphismAt_firstMap e (x := patch f x) (width hx)).comp (localDiffeomorphismAt_patch hf)
  refine ⟨(localDiffeomorphismAt_blockMap (firstFace_subset_core _ hface)).comp_of_eq hl rfl, fun z hz he => ?_⟩
  -- Two possible preimages to lift to. First one is automatic.
  rcases (blockMap_firstSingle hs hz).mp he.symm with rfl | rfl
  · exact ⟨_, (adaptedChart hr e hf hx hi).1, rfl, .rfl⟩
  -- For the second one, use an adapted chart in the other face
  -- coordinates, and precompose it with the lifted transition.
  obtain ⟨h, g, hv, heq, hg⟩ := seam_change hf hx e
  have eq : patch g (h x) = seam e (patch f x) := heq.eq_of_nhds
  have hp : (h x).1.1 = 0 := by
    change (patch g (h x)).1.1 = 0
    rw [eq, seam_fst]
    exact neg_eq_zero.mpr hx
  have hi' : g (h x).2 ∈ interior Pants.core := by
    change (patch g (h x)).2 ∈ _
    rw [eq]
    exact (seam_mem_interior e hx).mpr hi
  have compare : ∀ᶠ w in 𝓝 x,
      secondMap e.dst (patch g (h w)) = step e (firstMap e (patch f w)) := by
    filter_upwards [continuousAt_fst.fst.abs.eventually (gt_mem_nhds (width hx)), heq]
      with w hw hw'
    rw [step_firstMap _ hw]
    exact congrArg _ hw'
  refine ⟨_, (adaptedChart hr e.dst hg hp hi').2.comp hv, compare.self_of_nhds, ?_⟩
  filter_upwards [compare, hl.continuousAt.eventually (blockMap_step hface)] with w hw hw'
    using (congrArg blockMap hw).trans hw'

private theorem hasAdaptedChart (hr : 0 < ρ) {y : BlockPoint} (hy : y ∈ firstSingle e) :
    HasAdaptedChart ρ 0 (blockMap y) := by
  obtain ⟨t, ⟨hp, hi⟩, rfl⟩ := hy
  obtain ⟨x, f, rfl, hf⟩ := exists_patch t
  exact ⟨_, _, _, hasAdaptedLifts hr e hf hp hi, rfl⟩

end SeamChart

/-- Coverage of the single-seam stratum — here we have a vertical direction
given by the cuff angle. -/
public theorem hasAdaptedChart_single {ρ : ℝ} (hr : 0 < ρ) {e : Seam} {y : BlockPoint}
    (hy : y ∈ firstSingle e ∨ y ∈ secondSingle e) :
    HasAdaptedChart ρ 0 (blockMap y) := by
  rcases hy with hy | hy
  · exact SeamChart.hasAdaptedChart hr hy
  rw [← Seam.dst_source e] at hy
  have eq : blockMap (stepInv e.source y) = blockMap y :=
    (blockMap_stepInv (secondSingle_subset _ hy)).eq_of_nhds
  rw [← eq]
  exact SeamChart.hasAdaptedChart hr (mapsTo_stepInv_single e.source hy)

/-!
## Corner tori

Use developed coordinates for each fan (including the double
development at the exceptional corner), unwrapping both angles to ℝ.
Use the whole two-dimensional angular plane as common vertical
subspace.

Key inputs:

* The quotient charts given by the different petals of a fan have the
  same germ, and at a corner point we get **all** closed-block lifts
  via these petals.
* The quadrant developments are vertically affine in unwrapped
  coordinates (toric chart changes, with a translation also allowed).

Thus these quotient charts pass the cleanliness test on the corner
tori at depth parameter zero.
-/

section Fan

local notation "angles" => angularSubspace.prod angularSubspace

private noncomputable def liftedTurn (s : Sector) (c : ℝ) (x : CornerCoordinates) :
    CornerCoordinates :=
  ((x.2.1 - s.edge.twist s.cuff * x.1.1, s.edge.sign • x.2.2),
   (-x.1.1, (-s.edge.sign) • (x.1.2 + s.edge.twist s.cuff • x.2.2) + c))

private theorem liftedTurn_inc (s : Sector) (c : ℝ) (x v : CornerCoordinates) (hv : v ∈ angles) :
    liftedTurn s c (x + v) = liftedTurn s c x + liftedTurn s 0 v ∧ liftedTurn s 0 v ∈ angles := by
  constructor
  · unfold liftedTurn
    ext <;> simp only [Prod.fst_add, Prod.snd_add, zsmul_eq_mul] <;> ring
  · simp only [Submodule.mem_prod, mem_angularSubspace] at hv ⊢
    simp [liftedTurn, hv.1, hv.2]

private theorem liftedTurn_cornerProjection (s : Sector) (x : CornerCoordinates) :
    cornerProjection (liftedTurn s (s.edge.shift s.cuff) x) = s.turn (cornerProjection x) := by
  simp only [cornerProjection, liftedTurn, Sector.turn, AddCircle.coe_add, AddCircle.coe_zsmul]

/-- The development lifts to a map respecting angular translations. -/
private def HasLift (p : DevelopedSector) : Prop :=
  ∃ h g : CornerCoordinates → CornerCoordinates, Continuous h ∧
    (∀ x, cornerProjection (h x) = p.develop (cornerProjection x)) ∧
    ∀ x v, v ∈ angles → h (x + v) = h x + g v ∧ g v ∈ angles

private theorem hasLift_development (p : DevelopedSector) : HasLift p := by
  refine DevelopedSector.walk (P := HasLift) ?_ (DevelopedSector.fan_first p.fan) rfl ?_
  · rintro q _ ⟨h, g, hc, he, hi⟩
    let s := q.sector
    let c := s.edge.shift s.cuff
    refine ⟨liftedTurn s c ∘ h, liftedTurn s 0 ∘ g, ?_, fun x => ?_, fun x v hv => ?_⟩
    · refine Continuous.comp ?_ hc
      unfold liftedTurn
      fun_prop
    · rw [Function.comp_apply, liftedTurn_cornerProjection, he, DevelopedSector.develop_next]
    · rw [Function.comp_apply, (hi x v hv).1]
      exact liftedTurn_inc _ _ _ _ (hi x v hv).2
  · exact ⟨id, id, continuous_id, fun x => (DevelopedSector.develop_first _ _).symm, fun x v hv => ⟨rfl, hv⟩⟩

/-! ### Charts in the lifted coordinates -/

variable {x : CornerCoordinates} {ρ : ℝ}

private theorem petal_first (k : Fin 5) :
    developedSectorMap (DevelopedSector.first k) = sectorMap (Sector.first k) := by
  funext x
  rw [developedSectorMap, DevelopedSector.sector_first, DevelopedSector.develop_first]

private theorem adaptedChart_sector (hr : 0 < ρ) (s : Sector) (hx : (cornerProjection x).OnCore) :
    AdaptedChart ρ 0 angles (sectorMap s ∘ cornerProjection) x := by
  have hx₁ : x.1.1 = 0 := hx.1
  have hx₂ : x.2.1 = 0 := hx.2
  have hb := hx.mem_box Klein.width_pos
  exact AdaptedChart.prod s.edge.block (x := x)
    (.collar s.edge.cuff hb.1 (hx₁ ▸ hr))
    (.collar s.cuff hb.2 (hx₂ ▸ hr))

private theorem chart_sector (s : Sector) (hx : (cornerProjection x).OnCore) :
    LocalDiffeomorphismAt ⊤ (blockMap ∘ sectorMap s ∘ cornerProjection) x := by
  have hs := firstFace_subset_core _ (sectorMap_onCore s hx).1
  have hb := hx.mem_box Klein.width_pos
  exact ((localDiffeomorphismAt_blockMap hs).comp (localDiffeomorphismAt_sectorMap s hb)).comp (localDiffeomorphismAt_cornerProjection x)

private theorem chart_petal_germ {p q : DevelopedSector} (e : p.fan = q.fan)
    (hx : (cornerProjection x).OnCore) :
    blockMap ∘ developedSectorMap p ∘ cornerProjection =ᶠ[𝓝 x] blockMap ∘ developedSectorMap q ∘ cornerProjection :=
  (localDiffeomorphismAt_cornerProjection x).continuousAt.eventually (blockMap_developedSector_germ e hx)

private theorem chart_petal (p : DevelopedSector) (hx : (cornerProjection x).OnCore) :
    LocalDiffeomorphismAt ⊤ (blockMap ∘ developedSectorMap p ∘ cornerProjection) x := by
  refine LocalDiffeomorphismAt.congr ?_ (chart_petal_germ (DevelopedSector.fan_first p.fan).symm hx)
  rw [petal_first]
  exact chart_sector _ hx

/-- The unwrapped petal chart is the adapted sector chart precomposed with
a vertically affine coordinate change: the lifted development. -/
private theorem adaptedChart_petal (hr : 0 < ρ) (p : DevelopedSector)
    (hx : (cornerProjection x).OnCore) :
    AdaptedChart ρ 0 angles (developedSectorMap p ∘ cornerProjection) x := by
  obtain ⟨h, g, hc, he, hi⟩ := hasLift_development p
  have hh : developedSectorMap p ∘ cornerProjection = (sectorMap p.sector ∘ cornerProjection) ∘ h :=
    funext fun z => congrArg _ (he z).symm
  have hx' : (cornerProjection (h x)).OnCore := by rwa [he, DevelopedSector.develop_onCore_iff]
  rw [hh]
  apply (adaptedChart_sector hr p.sector hx').comp
  refine VerticalChange.of_increment ?_ rfl g (.of_forall fun z => hi z.1 z.2)
  -- h is a local diffeo at x by cancellation between charts.
  refine LocalDiffeomorphismAt.of_comp_left ?_ (chart_sector p.sector hx') hc.continuousAt
  have hφ := chart_petal p hx
  rw [hh] at hφ
  exact hφ

private theorem hasAdaptedLifts_petal (hr : 0 < ρ) (p : DevelopedSector)
    (hx : (cornerProjection x).OnCore) :
    HasAdaptedLifts ρ 0 (blockMap ∘ developedSectorMap p ∘ cornerProjection) angles x := by
  refine ⟨chart_petal p hx, fun y hy he => ?_⟩
  obtain ⟨q, hq, hqy⟩ := (blockMap_developedSector p hx hy).mp he.symm
  exact ⟨_, adaptedChart_petal hr q hx, hqy, chart_petal_germ hq hx⟩

/-- Coverage of the corners — we get both angular directions vertical. -/
public theorem hasAdaptedChart_sector (hr : 0 < ρ) (s : Sector) {x : CornerCoord} (hx : x.OnCore) :
    HasAdaptedChart ρ 0 (blockMap (sectorMap s x)) := by
  let p := DevelopedSector.base s
  obtain ⟨z, hz⟩ := cornerProjection_surjective (p.undevelop x)
  have he : p.develop (cornerProjection z) = x := by rw [hz, DevelopedSector.develop_undevelop]
  have hc : (cornerProjection z).OnCore := (p.develop_onCore_iff _).mp (he ▸ hx)
  exact ⟨_, _, z, hasAdaptedLifts_petal hr p hc, congrArg (blockMap ∘ sectorMap s) he⟩

/-- Cleanliness in the specific exceptional coordinates, with both angular
directions vertical. -/
public theorem hasAdaptedLifts_exc (hr : 0 < ρ) {x : CornerCoordinates}
    (hx : (cornerProjection x).OnCore) :
    HasAdaptedLifts ρ 0 (exceptionalChart ∘ cornerProjection) (angularSubspace.prod angularSubspace) x ∧ NearBoundary 0 (exceptionalChart (cornerProjection x)) := by
  constructor
  · have h := hasAdaptedLifts_petal hr (DevelopedSector.first 4) hx
    rw [petal_first] at h
    exact h
  · have h := (sectorMap_onCore (Sector.first 4) hx).1
    refine ⟨_, firstFace_subset_core _ h, rfl, le_of_not_gt fun hz => ?_⟩
    exact (firstFace_subset_frontier _ h).2 (depth_pos.mp hz)

end Fan

/-!
## ArcTorus

In the tube use ear and cuff coordinates in each block (in suitable
order), taking only the cuff angle as vertical. Work where the depth
in this cuff collar is strictly positive and very small compared to d.
Then even at or near the tips of an ear, we have the license to count
its pants as frozen. Thus any chart in that factor is adapted without
a vertical direction.
-/

open ArcTorus

section Tube

variable {ρ d : ℝ} {x : CornerCoordinates}

private theorem exists_branch_coordinates (b : Bool) {y : ArcTorus.ChartDomain}
    (e : toTubeCoordinates b y = cornerProjection x) :
    ∃ f : Plane → Plane, LocalDiffeomorphismAt ⊤ f x.1 ∧ Prod.map f projectAngle x = y ∧
      ∀ᶠ z in 𝓝 x, toTubeCoordinates b (Prod.map f projectAngle z) = cornerProjection z := by
  let flip (u : Plane) : Plane := (-u.1, 1 / 2 - u.2)
  have fl : LocalInverseAt ⊤ flip flip y.1 := by
    have hs : Smooth ⊤ flip := .of_contDiff (by unfold flip; fun_prop)
    have inv (u) : flip (flip u) = u := by simp [flip]
    exact ⟨hs _, hs _, .of_forall inv, .of_forall inv⟩
  obtain ⟨g, hg, ha⟩ : ∃ g, toTubeCoordinates b = Prod.map g id ∧ LocalDiffeomorphismAt ⊤ g y.1 := by
    cases b
    · exact ⟨projectAngle, rfl, localDiffeomorphismAt_projectAngle _⟩
    · exact ⟨projectAngle ∘ flip, rfl, (localDiffeomorphismAt_projectAngle _).comp fl.localDiffeomorphismAt⟩
  obtain ⟨k, hk⟩ := ha
  rw [hg] at e ⊢
  have h₁ : projectAngle x.1 = g y.1 := congrArg Prod.fst e.symm
  have h₂ : projectAngle x.2 = y.2 := congrArg Prod.snd e.symm
  refine ⟨k ∘ projectAngle, hk.symm.localDiffeomorphismAt.comp_of_eq (localDiffeomorphismAt_projectAngle _) h₁,
    Prod.ext ((congrArg k h₁).trans hk.eq) h₂, ?_⟩
  have ht : Tendsto (fun z : CornerCoordinates => projectAngle z.1) (𝓝 x) (𝓝 (g y.1)) := by
    rw [← h₁]
    exact (localDiffeomorphismAt_projectAngle _).continuousAt.comp continuousAt_fst
  exact (ht.eventually hk.right).mono fun z hz => Prod.ext hz rfl

private theorem adaptedChart_branch (b : Bool) (hw : |x.2.1| < Klein.width) (hr : x.2.1 < ρ)
    (hsmall : x.2.1 < d / 8)
    {f : Plane → Plane} (hf : LocalDiffeomorphismAt ⊤ (Pants.seamChart 0 ∘ f) x.1) :
    AdaptedChart ρ d (Submodule.prod ⊥ angularSubspace) (branch b ∘ Prod.map f projectAngle) x ∧
    depth (branch b (Prod.map f projectAngle x)) ≤ x.2.1 := by
  have eq : Pants.boundary (Pants.cuffL 0 x.2) = x.2.1 := Pants.boundary_cuff 0 (x := projectAngle x.2) hw
  have he (P : Prop) (hP : P) : AdaptedFactor ρ d (P ∧ Pants.boundary (Pants.cuffL 0 x.2) < d / 8)
      ⊥ (Pants.seamChart 0 ∘ f) x.1 :=
    .chart hf (.inr ⟨hP, eq ▸ hsmall⟩)
  cases b
  · exact ⟨AdaptedChart.prod false (x := x) (he _ rfl) (.collar 0 hw hr),
      (min_le_right ..).trans eq.le⟩
  · exact ⟨(AdaptedChart.prod true (x := x.swap) (.collar 0 hw hr) (he _ rfl)).comp vertical_swap,
      (min_le_left ..).trans eq.le⟩

/-- Germ identification of tube and block parametrizations on a given branch. -/
private theorem branch_germ {b : Bool} {y : ArcTorus.ChartDomain} (hy : toTubeCoordinates b y ∈ zone)
    (hlen : |y.1.2| ≤ 1 / 4) :
    ∀ᶠ w in 𝓝 y, blockMap (branch b w) = tube (toTubeCoordinates b w) := by
  have hm : |y.1.2| < 1 / 4 + radius := hlen.trans_lt (lt_add_of_pos_right _ tube_spec.pos)
  filter_upwards [(tube_spec.localDiffeomorphismAt_toTubeCoordinates b y).continuousAt.eventually ((tubeDomain_open _).mem_nhds hy),
    continuousAt_fst.snd.abs.eventually (gt_mem_nhds hm)] with w hw hw'
  obtain ⟨hp, hu⟩ := (toTubeCoordinates_tubeDomain _ _).mp hw
  exact (tube_spec.tube_toTubeCoordinates _ hp hu (le_of_lt hw')).symm

end Tube

/-- Cleanliness for the unwrapped tube chart in a shallow positive strip,
using the cuff angle as the vertical direction. -/
public theorem hasAdaptedLifts_tube {ρ d : ℝ} (hd : 3 * d < ρ) {x : CornerCoordinates}
    (hx : cornerProjection x ∈ ArcTorus.zone)
    (hu : 0 < x.2.1) (hsmall : x.2.1 < d / 8) :
    HasAdaptedLifts ρ d (tube ∘ cornerProjection) (Submodule.prod ⊥ angularSubspace) x ∧ NearBoundary d (tube (cornerProjection x)) := by
  have la := (tube_spec.la hx).comp (localDiffeomorphismAt_cornerProjection x)
  suffices lifts : ∀ z ∈ core, blockMap z = tube (cornerProjection x) →
      depth z ≤ d ∧ ∃ p, AdaptedChart ρ d (Submodule.prod ⊥ angularSubspace) p x ∧ p x = z ∧
        blockMap ∘ p =ᶠ[𝓝 x] tube ∘ cornerProjection by
    obtain ⟨z, hz, he⟩ := blockMap_surjective (tube (cornerProjection x))
    exact ⟨⟨la, fun t ht e => (lifts t ht e).2⟩, z, hz, he, (lifts z hz he).1⟩
  intro z hz he
  -- AdaptedFactor the tube parametrization through an ear, hitting z.
  obtain ⟨y, hy, e, hlen⟩ := tube_spec.preimage hx hu hz he
  have hy' : toTubeCoordinates z.block y ∈ zone := e ▸ hx
  obtain ⟨f, hf, eq, germ⟩ := exists_branch_coordinates _ e
  -- This gives an adapted chart and shows z has low depth.
  have hp := ((toTubeCoordinates_tubeDomain _ _).mp hy').1.trans tube_spec.small
  have ear := Pants.seamChart_invLocalDiffeomorphismAt 0 (Pants.mem_seamDomain hp hlen)
  obtain ⟨ha, hb⟩ := adaptedChart_branch z.block (x := x) (ρ := ρ)
    (hx.2.trans tube_spec.small) (by linarith only [hu, hsmall, hd]) hsmall
    (ear.localDiffeomorphismAt.comp_of_eq hf (congrArg Prod.fst eq))
  rw [eq, hy] at hb
  refine ⟨hb.trans (by linarith only [hu, hsmall]), _, ha, (congrArg _ eq).trans hy, ?_⟩
  -- Verify the germ.
  have ht : Tendsto (Prod.map f projectAngle) (𝓝 x) (𝓝 y) := by
    rw [← eq]
    exact (hf.prodMap (localDiffeomorphismAt_projectAngle _)).continuousAt
  filter_upwards [germ, ht.eventually (branch_germ hy' hlen)] with w hw heq
  exact heq.trans (congrArg _ hw)

end Yamabe.LowerBound.Block

end OAI
