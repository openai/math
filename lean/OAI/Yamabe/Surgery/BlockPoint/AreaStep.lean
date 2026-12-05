module
public import OAI.Yamabe.Surgery.BlockPoint.AreaData
public import OAI.Yamabe.Surgery.BlockPoint.SeamStepData
public import OAI.Yamabe.Surgery.BlockPoint.BasicInstances
import OAI.Yamabe.Surgery.BlockPoint.Area
import OAI.Yamabe.Surgery.BlockPoint.SeamStep
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Manifolds.TorusDifferential
import OAI.Yamabe.Manifolds.Differentiate.Rules
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Surgery.AreaPairing.AreaPair

namespace OAI

/-!
# Corner area sign

In corner coordinates, both raw areas are standard and we check the affine
turn map preserves up to the required sign. Transport this identity through
the local coordinate changes.
-/

namespace Yamabe.Surgery.BlockPoint

open Manifolds
open Seam (rotLo)

open Filter Topology ProductGeometry AreaPairing
open Klein (width)

/-! In corner coordinates the turn formula is signed symplectic. -/

private theorem smoothAt_turn (s : Sector) (x : CornerCoord) : SmoothAt 1 s.turn x := by
  unfold Sector.turn
  jet

private theorem tangent_turn (s : Sector) (x : CornerCoord) (v) :
    diff s.turn x v =
      ((v.2.1 - (s.edge.twist s.cuff : ℝ) * v.1.1, (s.edge.sign : ℝ) * v.2.2),
       (-v.1.1, -(s.edge.sign : ℝ) * (v.1.2 + (s.edge.twist s.cuff : ℝ) * v.2.2))) := by
  unfold Sector.turn
  dy
  simp only [zsmul_eq_mul, Int.cast_neg, add_zero]

private theorem area_turn (s : Sector) (x : CornerCoord) :
    (productArea Cyl.area Cyl.area).pull (diff s.turn x) =
      (s.edge.sign : ℝ) • productArea Cyl.area Cyl.area := by
  apply ext_pair
  intro u v
  rw [pull_pair, tangent_turn, tangent_turn, ContinuousAlternatingMap.smul_apply]
  simp only [prod_pair, cyl_pair, smul_eq_mul]
  ring

private theorem cancel_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] E} (h : Function.Surjective L) {a b : Alternating E ℝ 2}
    (he : a.pull L = b.pull L) : a = b := by
  apply ext_pair
  intro u v
  obtain ⟨u, rfl⟩ := h u
  obtain ⟨v, rfl⟩ := h v
  rw [← pull_pair, ← pull_pair, he]

/-! Transport back by the sector maps. -/

public theorem area_pull_step_sector (s : Sector) {x : CornerCoord}
    (hp : x.1.1 = 0) (hq : |x.2.1| < rotLo) :
    let z := sectorMap s x
    (area (step s.edge z)).pull (diff (step s.edge) z) =
      (s.edge.sign : ℝ) • area z := by
  dsimp only
  have wp : |x.1.1| < width := by rw [hp]; norm_num [width]
  have wq := hq.trans (by norm_num [rotLo, width] : rotLo < width)
  have wp' : |(s.turn x).1.1| < width := by simpa [Sector.turn, hp] using wq
  have wq' : |(s.turn x).2.1| < width := by simpa [Sector.turn] using wp
  have germ : step s.edge ∘ sectorMap s =ᶠ[𝓝 x] sectorMap s.next ∘ s.turn :=
    step_sectorMap s hp hq
  have here : LocalDiffeomorphismAt 1 (sectorMap s) x :=
    (localDiffeomorphismAt_sectorMap _ ⟨wp, wq⟩).of_le le_top
  have there : SmoothAt 1 (sectorMap s.next) (s.turn x) :=
    (localDiffeomorphismAt_sectorMap _ ⟨wp', wq'⟩).smoothAt.of_le le_top
  have both := there.comp (smoothAt_turn s x)
  have smooth : SmoothAt 1 (step s.edge) (sectorMap s x) :=
    here.smoothAt_comp_right_iff.mp (both.congr_of_eventuallyEq germ)
  have at_x : step s.edge (sectorMap s x) = sectorMap s.next (s.turn x) :=
    germ.self_of_nhds

  apply cancel_pull here.diff_bijective.2
  rw [Alternating.pull_smul, area_pull_sectorMap _ wp wq,
    ← Alternating.pull_comp, ← diff_comp smooth here.smoothAt,
    diff_congr germ, diff_comp there (smoothAt_turn s x),
    Alternating.pull_comp, at_x, area_pull_sectorMap _ wp' wq', area_turn]

end Yamabe.Surgery.BlockPoint

end OAI
