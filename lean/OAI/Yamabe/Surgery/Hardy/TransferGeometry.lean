module

public import OAI.Yamabe.Surgery.HardyProperties
public import OAI.Yamabe.Surgery.Hardy.MeasureBounds
public import OAI.Yamabe.Surgery.Seam.RotationData
public import OAI.Yamabe.Surgery.Pants.CollarTopology
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Surgery.Pants.Geometry
import OAI.Yamabe.Manifolds.Space.Local

namespace OAI

/-!
# Setting for sign and volume transfer

The geometric hypotheses at fixed choices of parameters, and first
consequences of the shape of the slit allowed in the hypotheses.
We use the interior pants measure for propagation.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.Hardy

open Set Filter Topology MeasureTheory
open Manifolds Monopole
open scoped Yamabe.NormedInstances

/-! ## The interior pants measure -/

open Klein (width)
open scoped ENNReal

theorem width_pos : 0 < width := by norm_num [Klein.width]

def μ : Measure Pants := Pants.metric.volumeMeasure.restrict (interior Pants.core)

theorem ae_interior : ∀ᵐ x ∂μ, x ∈ interior Pants.core :=
  ae_restrict_mem isOpen_interior.measurableSet

theorem μ_univ : μ univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [μ, Measure.restrict_apply_univ, ← Pants.volume_core]
  exact (measure_interior_of_null_frontier Pants.volume_frontier_core)

instance : IsFiniteMeasure μ :=
  ⟨by rw [μ_univ]; exact ENNReal.ofReal_lt_top⟩

theorem abs_lt_width {t r : ℝ} (ht : t ∈ Ioo 0 r) (hr : r ≤ width) :
    |t| < width := by
  rw [abs_of_pos ht.1]
  exact ht.2.trans_le hr

theorem μ_cuff (i : Fin 3) {s : Set CuffCoords}
    (hs : MeasurableSet s) (h : ∀ x ∈ s, x.1 ∈ Ioo 0 width) :
    μ (Pants.cuff i '' s) = volume s := by
  have hw x hx := abs_lt_width (h x hx) le_rfl
  have hc : Pants.cuff i '' s ⊆ interior Pants.core := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Pants.cuff_interior i (hw x hx)).mpr (h x hx).1
  rw [μ, Measure.restrict_apply' isOpen_interior.measurableSet,
    inter_eq_self_of_subset_left hc]
  exact Pants.volume_cuff i hs hw

/-- The slit height restriction only loses a null set. -/
theorem ae_avoid {d : ℝ} (hd : d ∈ Ioo 0 width) : ∀ᵐ x ∂μ, x.depth 0 ≠ d := by
  have H : μ (Pants.cuff 0 '' ({d} ×ˢ univ)) = 0 := by
    rw [μ_cuff 0 ((measurableSet_singleton d).prod MeasurableSet.univ)
      (fun x hx ↦ (mem_singleton_iff.mp hx.1).symm ▸ hd),
      Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rw [ae_iff]
  apply measure_mono_null _ H
  intro x hx
  have he : x.depth 0 = d := not_not.mp hx
  have hb : x ∈ Pants.band 0 := he.trans_lt hd.2
  exact ⟨_, ⟨(Pants.inverseCollar_fst 0 x hb).trans he, trivial⟩, Pants.cuff_inverseCollar 0 x hb⟩

/-- Positive mass available for the safe transverse variable. -/
theorem width_le_band : width ≤ μ.real (Pants.band 0) := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp
  have hs : Pants.cuff 0 '' (Ioo 0 width ×ˢ univ) ⊆ Pants.band 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact Pants.cuff_mem_band 0 (abs_lt_width hx.1 le_rfl)
  refine le_trans ?_ (measure_mono hs)
  rw [μ_cuff 0 (measurableSet_Ioo.prod MeasurableSet.univ) (fun _ h ↦ h.1),
    Measure.volume_eq_prod, Measure.prod_prod, UnitAddCircle.measure_univ,
    mul_one, Real.volume_Ioo, sub_zero]

theorem carries_cuff {r : ℝ} (hr : r ≤ width) :
    Carries (Pants.cuff 2) (cuffMeasure r) μ := by
  rw [cuffMeasure, intervalMeasure, Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  apply Carries.of_image_le (measurableSet_Ioo.prod MeasurableSet.univ)
  · exact fun x hx ↦ (Pants.continuousAt_cuff 2
      (abs_lt_width hx.1 hr)).continuousWithinAt
  · intro t ht hm
    exact (μ_cuff 2 hm fun x hx ↦ ⟨(ht hx).1.1, (ht hx).1.2.trans_le hr⟩).symm.le

/-! ## TransferGeometry -/

/-- Inclusion in slit-adapted order: the slit lies over a depth level of
the *second* pants in this order. -/
def inc (b : Bool) : Pants × Pants → BlockPoint := BlockPoint.mk b ∘ order b

theorem measurable_inc (b : Bool) : Measurable (inc b) :=
  (BlockPoint.continuous_mk b).measurable.comp (mp_order μ b).measurable

venues X E
variable [Boundaryless X] [CompactSpace X]

section
variable (X)

/-- Fixed geometric hypotheses. `r` is small enough that the exception
estimate applies and the seam steps are affine in cuff coordinates.
`A` dominates the bridge constants. -/
structure TransferGeometry where
  C : ℝ
  A : ℝ
  r : ℝ
  R : ℝ
  o : Orientation X
  g : Riemannian X
  a : X → TwistedAlmostKahler E
  ι : blockManifold ≃ X
  wall : Set X
  d : ℝ
  valid (x : X) : TwistedAlmostKahler.Valid o g a x
  cut : HardyCutoff ι wall d g (fun x ↦ (a x).axis) C
  exceptional : ExceptionalHardyBound ι g R A r
  short : ToricCorner.thin R 1 ≤ r
  rot : r ≤ Seam.rotLo
  A_one : 1 ≤ A
  inv_le : r⁻¹ ≤ A

end

namespace TransferGeometry

variable (c : TransferGeometry X)

abbrev L : ℝ := ToricCorner.thin c.R 1

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
theorem L_pos : 0 < c.L := Real.exp_pos _

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
theorem r_pos : 0 < c.r := c.L_pos.trans_le c.short

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
theorem r_width : c.r ≤ width :=
  c.rot.trans (by norm_num [Seam.rotLo, Klein.width])

abbrev q : BlockPoint → X := cutMap c.ι

def domain : Set BlockPoint := BlockPoint.core ∩ c.q ⁻¹' c.wallᶜ

section

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X]

theorem localDiffeomorphismAt {x : BlockPoint} (hx : x ∈ c.domain) : LocalDiffeomorphismAt ⊤ c.q x :=
  c.cut.la hx.1 hx.2

theorem continuousAt {x : BlockPoint} (hx : x ∈ c.domain) : ContinuousAt c.q x := by
  obtain ⟨_, h⟩ := c.localDiffeomorphismAt hx
  exact h.smoothAt.continuousAt

theorem open_here {x : BlockPoint} (hx : x ∈ c.domain) : c.q ⁻¹' c.wallᶜ ∈ 𝓝 x :=
  (c.continuousAt hx) (c.cut.wall_closed.isOpen_compl.mem_nhds hx.2)

theorem measurable_domain : MeasurableSet c.domain := by
  have he : c.domain = BlockPoint.core ∩ interior (c.q ⁻¹' c.wallᶜ) :=
    subset_antisymm
      (fun x hx ↦ ⟨hx.1, mem_interior_iff_mem_nhds.mpr (c.open_here hx)⟩)
      (fun x hx ↦ ⟨hx.1, interior_subset hx.2⟩)
  rw [he]
  have hc : IsClosed BlockPoint.core :=
    (Pants.isClosed_core.prod Pants.isClosed_core).preimage BlockPoint.continuous_coordinates
  exact hc.measurableSet.inter isOpen_interior.measurableSet

theorem interior_core : interior c.domain ⊆ interior BlockPoint.core :=
  interior_mono inter_subset_left

theorem mem_interior {x : BlockPoint} (hx : x ∈ c.domain) (hi : x ∈ interior BlockPoint.core) :
    x ∈ interior c.domain :=
  mem_interior_iff_mem_nhds.mpr
    (inter_mem (mem_interior_iff_mem_nhds.mp hi) (c.open_here hx))

end

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
/-- Product slices that miss the slit. -/
theorem safe (b : Bool) {x y : Pants}
    (hx : x ∈ interior Pants.core) (hy : y ∈ interior Pants.core)
    (h : y.depth 0 ≠ c.d ∨ x ∈ Pants.band 0) :
    inc b (x,y) ∈ interior c.domain := by
  have hi : inc b (x,y) ∈ interior BlockPoint.core := by
    rw [BlockPoint.mem_interior]
    cases b
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
  have hm := interior_subset hi
  refine c.mem_interior ⟨hm, ?_⟩ hi
  intro hw
  have hs := c.cut.slit hm hw
  have hs : y.depth 0 = c.d ∧ x ∉ Pants.band 0 := by
    cases b <;> exact hs
  exact h.elim (· hs.1) hs.2

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
theorem ae_inc (b : Bool) : ∀ᵐ z ∂μ.prod μ, inc b z ∈ interior c.domain := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_interior,
    Measure.quasiMeasurePreserving_snd.ae ae_interior,
    Measure.quasiMeasurePreserving_snd.ae (ae_avoid c.cut.height_mem)]
  exact fun (x,y) hx hy hd ↦ c.safe b hx hy (.inl hd)

end TransferGeometry

end Yamabe.Surgery.Hardy

end

end

end OAI
