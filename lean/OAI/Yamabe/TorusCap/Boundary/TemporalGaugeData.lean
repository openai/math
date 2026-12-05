module

public import OAI.Yamabe.Manifolds.Tube.Gluing
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.ThreeTorus
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.Manifolds.ProductModel
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.TorusCap.BoundaryFieldOps
public import OAI.Yamabe.Manifolds.Bundle.ParallelTransport

namespace OAI

/-! The temporal slab. -/

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.TemporalGauge

open Manifolds Set Filter Topology

/-- Closed interval on which the size is measured. -/
@[expose] def times : Side → Set ℝ
  | .neg => Icc (-(1/8)) 0
  | .pos => Icc 0 (1/8)
  | .both => Icc (-(1/8)) (1/8)

/-- Closed slab on which the size is measured. -/
@[expose] def slab (side : Side) : Set (ℝ × Tor3) :=
  times side ×ˢ univ

/-- Slab with outer ends removed. -/
@[expose] def halfOpen (side : Side) : Set (ℝ × Tor3) :=
  side.span (1/8) ×ˢ univ

/-- Vertical segment from seam to point, on `[0,1]`. -/
@[expose] def line (x : ℝ × Tor3) (t : ℝ) : ℝ × Tor3 :=
  (t * x.1, x.2)

variable {X : Type}

/-- Image of the closed slab. -/
@[expose] def core (t : Tube X Tor3) : Set X :=
  t.embedding '' slab t.side

variable {side : Side}

theorem mem_slab {x : ℝ × Tor3} : x ∈ slab side ↔ x.1 ∈ times side :=
  and_iff_left (mem_univ x.2)

theorem mem_halfOpen {x : ℝ × Tor3} :
    x ∈ halfOpen side ↔ x.1 ∈ side.span (1/8) :=
  and_iff_left (mem_univ x.2)

theorem slab_subset_span (side : Side) {w : ℝ} (hw : 1/8 < w) :
    slab side ⊆ side.span w ×ˢ univ := by
  refine prod_mono ?_ Subset.rfl
  intro x hx
  cases side with
  | neg => exact ⟨(neg_lt_neg hw).trans_le hx.1, hx.2⟩
  | pos => exact ⟨hx.1, hx.2.trans_lt hw⟩
  | both => exact ⟨(neg_lt_neg hw).trans_le hx.1, hx.2.trans_lt hw⟩

theorem slab_subset_domain {t : Tube X Tor3} (hw : 1/8 < t.width) :
    slab t.side ⊆ t.domain :=
  slab_subset_span t.side hw

theorem halfOpen_subset_slab : halfOpen side ⊆ slab side := by
  refine prod_mono ?_ Subset.rfl
  cases side with
  | neg => exact Ioc_subset_Icc_self
  | pos => exact Ico_subset_Icc_self
  | both => exact Ioo_subset_Icc_self

theorem seam_mem_halfOpen (side : Side) (y : Tor3) : (0, y) ∈ halfOpen side :=
  mem_halfOpen.mpr (side.zero_mem (by norm_num))

theorem seam_mem_slab (side : Side) (y : Tor3) : (0, y) ∈ slab side :=
  halfOpen_subset_slab (seam_mem_halfOpen side y)

theorem isCompactness_slab (side : Side) : IsCompact (slab side) := by
  refine IsCompact.prod ?_ isCompact_univ
  cases side <;> exact isCompact_Icc

theorem isCompactness_core [TopologicalSpace X] [Space X]
    {t : Tube X Tor3} (ht : t.Regular) (hw : 1/8 < t.width) :
    IsCompact (core t) :=
  (isCompactness_slab _).image_of_continuousOn
    (ht.smoothOn.continuousOn.mono (slab_subset_domain hw))

-- Unfold torus charts here to keep imports small.
private theorem ud_tor : UniqueDiffOnLeaves (univ : Set Tor3) := by
  intro y _
  unfold UniqueDiffWithinLeaf
  rw [show leafTargetOn y univ = leafTarget y by simp [leafTargetOn, leafTarget], leafTarget_torus]
  apply Metric.isOpen_ball.uniqueDiffOn
  simp [coord_torus]

theorem ud_slab (side : Side) : UniqueDiffOnLeaves (slab side) := by
  refine UniqueDiffOnLeaves.prod (uniqueDiffOnLeaves_of_uniqueDiffOn ?_) ud_tor
  cases side <;> exact uniqueDiffOn_Icc (by norm_num)

theorem ud_halfOpen (side : Side) : UniqueDiffOnLeaves (halfOpen side) := by
  refine UniqueDiffOnLeaves.prod (uniqueDiffOnLeaves_of_uniqueDiffOn ?_) ud_tor
  cases side with
  | neg => exact uniqueDiffOn_Ioc _ _
  | pos => exact uniqueDiffOn_Ico _ _
  | both => exact uniqueDiffOn_Ioo _ _

theorem halfOpen_subset_domain {t : Tube X Tor3} (hw : 1/8 < t.width) :
    halfOpen t.side ⊆ t.domain :=
  halfOpen_subset_slab.trans (slab_subset_domain hw)

theorem halfOpen_mem_nhdsWithin {t : Tube X Tor3} (hw : 1/8 < t.width) {x : ℝ × Tor3}
    (hx : x ∈ halfOpen t.side) :
    halfOpen t.side ∈ 𝓝[t.domain] x := by
  have he := t.shrink_domain (by norm_num) hw.le (z := x)
  have hn : {y : ℝ × Tor3 | |y.1| < 1/8} ∈ 𝓝[t.domain] x :=
    mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds (he.mp hx).2)
  refine mem_of_superset (inter_mem self_mem_nhdsWithin hn) ?_
  exact fun _ hy => (t.shrink_domain (by norm_num) hw.le).mpr hy

theorem isOpen_image_halfOpen [TopologicalSpace X] [Space X]
    {t : Tube X Tor3} (ht : t.Regular) (hw : 1/8 < t.width) :
    IsOpen (t.embedding '' halfOpen t.side) :=
  (ht.shrink (by norm_num) hw.le).isOpen

end Yamabe.TorusCap.Boundary.TemporalGauge

end
end
end OAI

namespace OAI

/-!
# Temporal gauge size on a fixed flat collar

The tube width requirement is `1/8 < t.width`. The size below is a guard
for boundary compactness. It belongs to raw configurations: on an abstract
tube, use after cutting (`tubeSize`); for Sobolev, use on the underlying
raw configuration.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.TorusCap.Boundary.TemporalGauge

open Manifolds Monopole Collar Set

/-- Iterated tangential covariant derivative. -/
def covIter (θ : TorusAngles) (i : Fin 3) (k : ℕ) (f : Tor3 → TangentialFiber) :
    Tor3 → TangentialFiber :=
  (nablaTangentialFiber θ i)^[k] f

/-- Temporal gauge gauge: trivialize by parallel transport from the seam. -/
def tempGauge (z : Configuration Cyl) (x : Cyl) : SpinGaugeGroup :=
  ((1 : Bundle Cyl SpinGaugeGroup).parallelTransport (joinConn 0 z.A) (line x))⁻¹

/-- Temporal gauge representative within the closed slab. -/
def temp (side : Side) (z : Configuration Cyl) : Configuration Cyl :=
  (1 : Bundle Cyl SpinGaugeGroup).actWithin 1 (tempGauge z) z (slab side)

/-- Tangential fields centered at a flat reference, at a given time. -/
def wave (θ : TorusAngles) (z : Configuration Cyl) (s : ℝ) (y : Tor3) : TangentialFiber :=
  (pack (z (s,y))).tan - flatReference θ

open Classical in
/-- Size controlling a few derivatives of the temporal wave, for C⁶ configuration.
Off this locus, set to zero so that locality holds without any assumptions. -/
def size (side : Side) (θ : TorusAngles) (z : Configuration Cyl) : ℝ :=
  if (1 : Bundle Cyl SpinGaugeGroup).SmoothConfigOn 6 z (slab side) then
    ⨆ p : (Fin 3 × Fin 5) × slab side,
      ‖covIter θ p.1.1 (p.1.2 : ℕ)
        (wave θ (temp side z) p.2.val.1) p.2.val.2‖
  else 0

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Size in the cylindrical framing of a tube of width `>1/8`. -/
def tubeSize (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup) (θ : TorusAngles)
    (z : Configuration X) : ℝ :=
  size t.side θ (cutConfig t B z)

end Yamabe.TorusCap.Boundary.TemporalGauge

end

end

end OAI
