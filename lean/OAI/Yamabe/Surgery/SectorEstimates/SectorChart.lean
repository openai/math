module

public import OAI.Yamabe.Surgery.SectorEstimates.Block
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-!
# Basic facts on sector plots on boxes
-/

public section

namespace Yamabe.Surgery.SectorEstimates
open Manifolds Set
open scoped Yamabe.NormedInstances

lemma swap_box {p : CornerCoord} {r : ℝ} (h : p ∈ CornerCoord.box r) :
    p.swap ∈ CornerCoord.box r := ⟨h.2,h.1⟩

lemma box_mono {p : CornerCoord} {r r' : ℝ} (h : p ∈ CornerCoord.box r) (hle : r ≤ r') :
    p ∈ CornerCoord.box r' := ⟨h.1.trans_le hle,h.2.trans_le hle⟩

variable {S R D w y : ℝ} {p : CornerCoord}

lemma Size.trans_pos (h : Size S R D w y) : 0 < y :=
  (Real.exp_pos _).trans_le h.trans_lower

lemma Size.quad (h : Size S R D w y) (hp : p ∈ box w y) :
    p.InQuadrant :=
  ⟨hp.1.1, le_trans (by linarith [h.trans_pos]) hp.2.1⟩

lemma Size.small (h : Size S R D w y) {r : ℝ} (hr : 2 * ToricCorner.thin R 0.9 < r)
    (hp : p ∈ box w y) : p ∈ CornerCoord.box r := by
  constructor
  · rw [abs_of_nonneg (h.quad hp).1]
    exact hp.1.2.trans_lt (by linarith [h.width_small])
  · rw [abs_of_nonneg (h.quad hp).2]
    exact hp.2.2.trans_lt (by linarith [h.trans_upper])

lemma plot_core (i) (hp : p ∈ CornerCoord.box Klein.width)
    (hq : p.InQuadrant) : plot i p ∈ BlockPoint.core := by
  rcases i with ⟨s, _|_⟩
  · exact (BlockPoint.sectorMap_mem_core s hp).mpr hq
  · exact (BlockPoint.sectorMap_mem_core s (swap_box hp)).mpr ⟨hq.2, hq.1⟩

lemma plot_interior (i) (hp : p ∈ CornerCoord.box Klein.width)
    (hx : 0 < p.1.1) (hy : 0 < p.2.1) :
    plot i p ∈ interior BlockPoint.core := by
  rcases i with ⟨s, _|_⟩
  · exact (BlockPoint.sectorMap_mem_interior s hp).mpr ⟨hx,hy⟩
  · exact (BlockPoint.sectorMap_mem_interior s (swap_box hp)).mpr ⟨hy,hx⟩

lemma injective_plot (i) : InjOn (plot i) (CornerCoord.box Klein.width) := by
  rcases i with ⟨s, _|_⟩
  · intro p hp q hq he
    exact ((BlockPoint.sectorMap_injective s s hp hq).mp he).2
  · intro p hp q hq he
    exact Prod.swap_injective ((BlockPoint.sectorMap_injective s s (swap_box hp) (swap_box hq)).mp he).2

lemma smoothAt_plot (i) (hp : p ∈ CornerCoord.box Klein.width) : SmoothAt ⊤ (plot i) p := by
  rcases i with ⟨s, _|_⟩
  · exact (BlockPoint.localDiffeomorphismAt_sectorMap s hp).smoothAt
  · exact (BlockPoint.localDiffeomorphismAt_sectorMap s (swap_box hp)).smoothAt.comp LocalDiffeomorphismAt.swap.smoothAt

lemma diff_plot_true (s : Sector) (hp : p ∈ CornerCoord.box Klein.width) :
    diff (plot (s,true)) p =
      diff (BlockPoint.sectorMap s) p.swap ∘L
        (ContinuousLinearEquiv.prodComm ℝ (ℝ × ℝ) (ℝ × ℝ)).toContinuousLinearMap := by
  change diff (BlockPoint.sectorMap s ∘ Prod.swap) p = _
  rw [diff_comp ((BlockPoint.localDiffeomorphismAt_sectorMap s (swap_box hp)).smoothAt.of_le le_top) LocalDiffeomorphismAt.swap.smoothAt]
  change _ ∘L diff (fun x : CornerCoord ↦ (x.2,x.1)) p = _
  rw [diff_prodMk smoothAt_snd smoothAt_fst, diff_prod2, diff_prod1]
  rfl

end Yamabe.Surgery.SectorEstimates

end

end OAI
