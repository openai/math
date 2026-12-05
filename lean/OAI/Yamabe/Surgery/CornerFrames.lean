module

public import OAI.Yamabe.Surgery.BlockAssembly
public import OAI.Yamabe.Surgery.ExceptionalChart
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Manifolds.AtlasLocalCharts

namespace OAI

/-!
# The exceptional half-turn chart in blockManifold

Uniformize the local petal-fiber description around the exceptional
corner torus by compactness. The four petals (two sectors, developed
twice around) cover the normal plane; their only global overlap as
ambient chart values comes from deck action swapping opposite petals.
-/

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.Surgery

open Set Filter Topology Manifolds CornerCoord BlockPoint

namespace ExceptionalCoordinates

abbrev f : CornerCoord → blockManifold :=
  blockMap ∘ sectorMap (Sector.first 4)

private theorem f_developedSector :
    f = blockMap ∘ developedSectorMap (DevelopedSector.first 4) := by
  ext x
  simp only [f, Function.comp_apply, developedSectorMap, DevelopedSector.sector_first, DevelopedSector.develop_first]

structure IsDevelopedChartAt (x : CornerCoord) : Prop where
  small : x ∈ box Klein.width
  chart : LocalDiffeomorphismAt ⊤ f x
  agrees : ∀ p : DevelopedSector, p.fan = 4 → f x = blockMap (developedSectorMap p x)
  fiber : ∀ z ∈ core, f x = blockMap z →
    ∃ p : DevelopedSector, p.fan = 4 ∧ developedSectorMap p x = z

private theorem at_torus (x : CornerCoord) (hx : x.OnCore) :
    ∀ᶠ y in 𝓝 x, IsDevelopedChartAt y := by
  have hf := DevelopedSector.fan_first 4
  have hs : x ∈ box Klein.width := hx.mem_box (by norm_num [Klein.width])
  have hc : sectorMap (Sector.first 4) x ∈ core :=
    firstFace_subset_core _ (sectorMap_onCore _ hx).1
  have hl : LocalDiffeomorphismAt ⊤ f x := (localDiffeomorphismAt_blockMap hc).comp (localDiffeomorphismAt_sectorMap _ hs)
  have he : ∀ᶠ y in 𝓝 x, ∀ p : DevelopedSector, p.fan = 4 →
      f y = blockMap (developedSectorMap p y) := by
    apply eventually_all.mpr
    intro p
    by_cases hp : p.fan = 4
    · rw [f_developedSector]
      filter_upwards [blockMap_developedSector_germ (hf.trans hp.symm) hx] with y hy
      exact fun _ => hy
    · simp [hp]
  filter_upwards [(isOpen_box _).mem_nhds hs, hl.eventually, he,
      blockMap_developedSector_germ_fiber (DevelopedSector.first 4) hx] with y hy hy' hy'' hy'''
  refine ⟨hy, hy', hy'', fun z hz h => ?_⟩
  rw [f_developedSector] at h
  simpa only [hf] using (hy''' z hz).mp h

private theorem exists_radius :
    ∃ r : ℝ, 0 < r ∧ r ≤ Klein.width ∧ ∀ x ∈ box r, IsDevelopedChartAt x := by
  obtain ⟨r, hr, h⟩ := uniform_box at_torus
  exact ⟨min r Klein.width, lt_min hr (by norm_num [Klein.width]), min_le_right _ _,
    fun x hx => h x (box_mono (min_le_left _ _) hx)⟩

def radius : ℝ := exists_radius.choose

theorem radius_spec : 0 < radius ∧ radius ≤ Klein.width ∧
    ∀ x ∈ box radius, IsDevelopedChartAt x :=
  exists_radius.choose_spec

theorem in_box {x} (hx : x ∈ box radius) : IsDevelopedChartAt x :=
  radius_spec.2.2 x hx

/-- Fiber calculation. Pick a petal over y that lands in the closed
blocks; using fiber completeness over x we see the same block point
from a petal over x. Now compare literally in the blocks. -/
theorem fiber {x y} (hx : x ∈ box radius) (hy : y ∈ box radius) :
    f x = f y ↔ x = y ∨ x = deck y := by
  have gx := in_box hx
  have gy := in_box hy
  constructor
  · intro h
    obtain ⟨q, hq, hquad⟩ := DevelopedSector.exists_quadrant 4 y
    have ysmall := (DevelopedSector.develop_mem_box hq).mpr gy.small
    have hc : developedSectorMap q y ∈ core :=
      (sectorMap_mem_core q.sector ysmall).mpr hquad
    obtain ⟨p, hp, hpq⟩ := gx.fiber _ hc (h.trans (gy.agrees q hq))
    have xsmall := (DevelopedSector.develop_mem_box hp).mpr gx.small
    obtain ⟨hs, hd⟩ := (sectorMap_injective p.sector q.sector xsmall ysmall).mp hpq
    rcases (DevelopedSector.sector_develop_eq_iff hs x y).mp hd with h | h
    · left; exact h.2
    · right; exact h.2
  · rintro (rfl | rfl)
    · rfl
    · rw [gy.agrees DevelopedSector.extra0 (by decide)]
      exact congrArg blockMap (by rw [developedSectorMap, DevelopedSector.develop_extra0]; rfl)

end ExceptionalCoordinates

@[expose] def exceptionalChart : ExceptionalChart blockManifold where
  width := ExceptionalCoordinates.radius
  pos := ExceptionalCoordinates.radius_spec.1
  map := ExceptionalCoordinates.f
  la hx := (ExceptionalCoordinates.in_box hx).chart
  fiber := ExceptionalCoordinates.fiber

theorem exceptionalChart_width_le : exceptionalChart.width ≤ Klein.width :=
  ExceptionalCoordinates.radius_spec.2.1

theorem exceptionalChart_apply (x : CornerCoord) :
    exceptionalChart x = blockMap (sectorMap (Sector.first 4) x) := rfl

theorem exceptionalChart_apply_all {p : DevelopedSector} (hp : p.fan = 4)
    {x} (hx : x ∈ box exceptionalChart.width) :
    exceptionalChart x = blockMap (sectorMap p.sector (p.develop x)) :=
  (ExceptionalCoordinates.in_box hx).agrees p hp

theorem blockMap_sectorMap_exceptional {s : Sector} (hs : s.fan = 4)
    {x} (hx : x ∈ box exceptionalChart.width) :
    blockMap (sectorMap s x) = exceptionalChart ((DevelopedSector.base s).undevelop x) := by
  have hp : (DevelopedSector.base s).fan = 4 := hs
  simpa using (exceptionalChart_apply_all hp ((DevelopedSector.undevelop_mem_box hp).mpr hx)).symm

theorem blockMap_eq_exceptionalChart_iff {z : BlockPoint} (hz : z ∈ core)
    {x} (hx : x ∈ box exceptionalChart.width) :
    blockMap z = exceptionalChart x ↔
      ∃ p : DevelopedSector, p.fan = 4 ∧ z = sectorMap p.sector (p.develop x) := by
  constructor
  · intro h
    obtain ⟨p, hp, e⟩ := (ExceptionalCoordinates.in_box hx).fiber z hz h.symm
    exact ⟨p, hp, e.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact (exceptionalChart_apply_all hp hx).symm

theorem blockMap_mem_exceptionalChart_core {z : BlockPoint} (hz : z ∈ core) :
    blockMap z ∈ exceptionalChart '' {x | OnCore x} ↔
      ∃ (s : Sector) (x : CornerCoord), s.fan = 4 ∧ OnCore x ∧ z = sectorMap s x := by
  constructor
  · rintro ⟨x, (hx : OnCore x), h⟩
    obtain ⟨p, hp, e⟩ :=
      (blockMap_eq_exceptionalChart_iff hz (hx.mem_box exceptionalChart.pos)).mp h.symm
    exact ⟨p.sector, _, hp, (p.develop_onCore_iff _).mpr hx, e⟩
  · rintro ⟨s, x, hs, hx, rfl⟩
    refine ⟨(DevelopedSector.base s).undevelop x, ?_,
      (blockMap_sectorMap_exceptional hs (hx.mem_box exceptionalChart.pos)).symm⟩
    apply ((DevelopedSector.base s).develop_onCore_iff _).mp
    simpa using hx

end Yamabe.Surgery

end

end

end OAI
