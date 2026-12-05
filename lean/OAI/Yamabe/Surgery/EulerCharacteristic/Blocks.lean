module

public import OAI.Yamabe.Surgery.BlockAssembly
public import OAI.Yamabe.Surgery.EulerCharacteristic.Valuation
import OAI.Yamabe.Surgery.BlockPoint.Topology
import OAI.Yamabe.Surgery.BlockPoint.SeamStep
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Surgery.EulerCharacteristic.Pants

namespace OAI

/-!
# Computing the Euler characteristic by attaching quotient strata

The closed-block images need not be embedded. Instead compute `EulerValuation` of:
* the corner strata, each individually presented by a torus (exceptional
  one by torus modulo half translation);
* the union of open seam strata, taking each pair's first-factor side;
* the block interiors (pants product).

The fiber theorems let us check the separation required for attachments. In
particular `EulerValuation.image` permits precisely the behavior we have along frontiers.
-/

set_option autoImplicit false

noncomputable section

namespace Yamabe.Surgery.EulerCharacteristic

open Set Topology BlockPoint

local notation "T" => UnitAddCircle

def pad (x : T × T) : CornerCoord := ((0, x.1), (0, x.2))

lemma pad_core (x : T × T) : (pad x).OnCore := ⟨rfl, rfl⟩

lemma width0 : |(0 : ℝ)| < Klein.width := by norm_num [Klein.width]

lemma proj_continuous : ContinuousOn blockMap core :=
  fun _ hz => (localDiffeomorphismAt_blockMap hz).continuousAt.continuousWithinAt

lemma cuff_continuous (i : Fin 3) : Continuous fun x : T => Pants.cuff i (0, x) :=
  continuous_iff_continuousAt.2 fun x =>
    (Pants.continuousAt_cuff i (x := (0, x)) width0).comp
      (continuousAt_const.prodMk continuousAt_id)

/-! ## Attaching the corners -/

def corner (k : Fin 5) (x : T × T) : blockManifold :=
  blockMap (sectorMap (Sector.first k) (pad x))

lemma corner_eq (k : Fin 5) (x : T × T) :
    corner k x = blockMap (developedSectorMap (DevelopedSector.first k) (pad x)) := by
  rw [developedSectorMap, DevelopedSector.develop_first]
  rfl

lemma corner_continuous (k : Fin 5) : Continuous (corner k) := by
  apply proj_continuous.comp_continuous
  · exact (continuous_mk _).comp
      (((cuff_continuous _).comp continuous_fst).prodMk ((cuff_continuous _).comp continuous_snd))
  · exact fun x => firstFace_subset_core _ (sectorMap_onCore _ (pad_core x)).1

lemma corner_closed (k : Fin 5) : IsClosed (range (corner k)) :=
  (isCompact_range (corner_continuous k)).isClosed

lemma corner_eulerValuation (k : Fin 5) : EulerValuation (range (corner k)) 0 := by
  by_cases hk : k = 4
  · refine EulerValuation.exceptional (corner_continuous k) ?_
    rintro ⟨x, x'⟩ ⟨y, y'⟩
    rw [corner_eq, corner_eq, blockMap_sector_eq_iff (pad_core _) (pad_core _)]
    simp [pad, CornerCoord.deck, hk]
  · refine EulerValuation.torus.param (corner_continuous k) ?_
    rintro ⟨x, x'⟩ ⟨y, y'⟩ h
    rw [corner_eq, corner_eq, blockMap_sector_eq_iff (pad_core _) (pad_core _)] at h
    simpa [pad, hk] using h

def corners : Set blockManifold := ⋃ k, range (corner k)

lemma corners_closed : IsClosed corners :=
  isClosed_iUnion_of_finite corner_closed

lemma corners_eulerValuation : EulerValuation corners 0 := by
  have sep : Pairwise (fun i j => Disjoint (closure (range (corner i))) (range (corner j))) := by
    intro i j hij
    rw [(corner_closed _).closure_eq, disjoint_right]
    rintro _ ⟨y, rfl⟩ ⟨x, h⟩
    rw [corner_eq, corner_eq, blockMap_sector_eq_iff (pad_core _) (pad_core _),
      DevelopedSector.fan_first, DevelopedSector.fan_first] at h
    exact hij h.1
  simpa only [corners, Finset.sum_const_zero] using EulerValuation.iUnion _ _ corner_eulerValuation sep

lemma mem_corners (s : Sector) (z : CornerCoord) (hz : z.OnCore) :
    blockMap (sectorMap s z) ∈ corners := by
  let p := DevelopedSector.base s
  let y := p.undevelop z
  have e : p.develop y = z := p.develop_undevelop z
  have hy : y.OnCore := (p.develop_onCore_iff y).1 (e.symm ▸ hz)
  let x := (y.1.2, y.2.2)
  have pa : pad x = y :=
    Prod.ext (Prod.ext hy.1.symm rfl) (Prod.ext hy.2.symm rfl)
  have zz : sectorMap s z = developedSectorMap p y := by rw [developedSectorMap, e]; rfl
  refine mem_iUnion.mpr ⟨p.fan, x, ?_⟩
  rw [corner_eq, pa, zz, blockMap_sector_eq_iff hy hy]
  exact ⟨DevelopedSector.fan_first _, Or.inl rfl⟩

/-! ## Seams -/

lemma firstSingle_eulerValuation (e : Seam) : EulerValuation (firstSingle e) 0 := by
  let f (x : T × Pants) := firstMap e ((0, x.1), x.2)
  have fc : Continuous f :=
    (continuous_mk _).comp (((cuff_continuous _).comp continuous_fst).prodMk continuous_snd)
  have eq : firstSingle e = f '' (univ ×ˢ interior Pants.core) := by
    ext z
    constructor
    · rintro ⟨⟨⟨a, x⟩, y⟩, ⟨ha, hy⟩, rfl⟩
      change a = 0 at ha
      subst a
      exact ⟨(x, y), ⟨trivial, hy⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨rfl, hx.2⟩, rfl⟩
  rw [eq]
  refine (EulerValuation.circle.prod pants).image fc.continuousOn ?_
  intro x hx y hy h
  change firstMap e _ = firstMap e _ at h
  rw [firstMap_injective] at h
  · exact congrArg (fun z => (z.1.2, z.2)) h.2
  · exact width0
  · exact width0

def singles : Set BlockPoint := ⋃ e, firstSingle e

lemma singles_eulerValuation : EulerValuation singles 0 := by
  have sep : Pairwise (fun i j => Disjoint (closure (firstSingle i)) (firstSingle j)) := by
    intro i j hij
    rw [disjoint_left]
    intro z hz hz'
    exact hij (firstFace_unique (closure_minimal (firstSingle_subset _) (isClosed_firstFace _) hz)
      (firstSingle_subset _ hz'))
  simpa only [singles, Finset.sum_const_zero] using EulerValuation.iUnion _ _ firstSingle_eulerValuation sep

lemma singleton_fiber {x y : BlockPoint} {e : Seam} (hx : x ∈ singles) (hy : y ∈ firstFace e)
    (he : blockMap x = blockMap y) : x = y := by
  obtain ⟨d, hx⟩ := mem_iUnion.mp hx
  rw [blockMap_firstSingle hx (firstFace_subset_core _ hy)] at he
  apply he.resolve_right
  rintro rfl
  exact (mem_secondSingle_iff.mp (mapsTo_step_single _ hx)).2 _ hy

lemma seam_eulerValuation : EulerValuation (blockMap '' singles) 0 := by
  have hc : closure singles ⊆ ⋃ e, firstFace e :=
    closure_minimal (iUnion_mono firstSingle_subset)
      (isClosed_iUnion_of_finite isClosed_firstFace)
  refine singles_eulerValuation.image
    (proj_continuous.mono (hc.trans (iUnion_subset firstFace_subset_core))) ?_
  intro x hx y hy
  obtain ⟨e, hy⟩ := mem_iUnion.mp (hc hy)
  exact singleton_fiber hx hy

lemma seams_disjoint : Disjoint (closure corners) (blockMap '' singles) := by
  rw [corners_closed.closure_eq, disjoint_right]
  rintro _ ⟨x, hx, rfl⟩ hc
  obtain ⟨k, y, he⟩ := mem_iUnion.mp hc
  obtain ⟨hf, hs⟩ := sectorMap_onCore (Sector.first k) (pad_core y)
  obtain rfl := singleton_fiber hx hf he.symm
  obtain ⟨d, hd⟩ := mem_iUnion.mp hx
  exact (mem_firstSingle_iff.mp hd).2 _ hs

lemma boundary_image : blockMap '' frontier core = corners ∪ blockMap '' singles := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [isClosed_core.frontier_eq] at hz
    rcases core_cases hz.1 with hi | ⟨e, he⟩ | ⟨e, he⟩ | ⟨s, y, hy, rfl⟩
    · exact (hz.2 hi).elim
    · exact Or.inr ⟨z, mem_iUnion.mpr ⟨e, he⟩, rfl⟩
    · rw [← Seam.dst_source e] at he
      exact Or.inr ⟨_, mem_iUnion.mpr ⟨e.source, mapsTo_stepInv_single _ he⟩,
        (blockMap_stepInv (secondSingle_subset _ he)).self_of_nhds⟩
    · exact Or.inl (mem_corners _ _ hy)
  · rintro (h | ⟨z, hz, rfl⟩)
    · obtain ⟨k, y, rfl⟩ := mem_iUnion.mp h
      exact ⟨_, firstFace_subset_frontier _ (sectorMap_onCore _ (pad_core y)).1, rfl⟩
    · obtain ⟨e, he⟩ := mem_iUnion.mp hz
      exact ⟨_, firstFace_subset_frontier _ (firstSingle_subset _ he), rfl⟩

lemma boundary_eulerValuation : EulerValuation (blockMap '' frontier core) 0 := by
  rw [boundary_image]
  exact corners_eulerValuation.union seam_eulerValuation seams_disjoint

/-! ## The remaining interiors -/

lemma bulk_eulerValuation : EulerValuation (blockMap '' interior core) 2 := by
  have cb : EulerValuation (univ : Set Bool) 2 := by
    rw [show univ = ({false} : Set Bool) ∪ {true} by ext x; cases x <;> simp]
    exact EulerValuation.union (.singleton _) (.singleton _) (by simp)
  have ci : EulerValuation (interior core) 2 := by
    have eq : interior core = homeomorph.symm ''
        (univ ×ˢ (interior Pants.core ×ˢ interior Pants.core)) := by
      rw [homeomorph.image_symm]
      ext z
      simp only [mem_preimage, mem_prod, mem_univ, true_and]
      exact BlockPoint.mem_interior
    rw [eq]
    exact (cb.prod (pants.prod pants)).image homeomorph.symm.continuous.continuousOn
      (fun _ _ _ _ => homeomorph.symm.injective.eq_iff.mp)
  refine ci.image ?_ ?_ <;> rw [BlockPoint.closure_interior]
  · exact proj_continuous
  · exact fun _ hx _ hy => (blockMap_interior hx hy).mp

public theorem blocks : EulerValuation (univ : Set blockManifold) 2 := by
  have cover : blockMap '' frontier core ∪ blockMap '' interior core = univ := by
    rw [← image_union, isClosed_core.frontier_eq, sdiff_union_of_subset interior_subset]
    exact eq_univ_of_forall blockMap_surjective
  have sub : frontier core ⊆ core := isClosed_core.frontier_subset
  have closed : IsClosed (blockMap '' frontier core) :=
    ((isCompact_core.of_isClosed_subset isClosed_frontier sub).image_of_continuousOn
      (proj_continuous.mono sub)).isClosed
  rw [← cover]
  refine boundary_eulerValuation.union bulk_eulerValuation ?_
  rw [closed.closure_eq, disjoint_right]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  obtain rfl := (blockMap_interior hx (sub hy)).mp he.symm
  exact hy.2 hx

end Yamabe.Surgery.EulerCharacteristic

end

end OAI
