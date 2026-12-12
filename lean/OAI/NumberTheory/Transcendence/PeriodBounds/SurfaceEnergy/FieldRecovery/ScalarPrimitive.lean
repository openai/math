module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.PairMinimum
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LocalVariation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshCosts

/-!
# Scalar identification via local primitive

*Arithmetic estimates* §C.9. In the scalar case the zero signed form is valid,
because all forms vanish (bounded by area).
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

def blank : Form ℝ := ⟨fun _ _ => 0⟩

@[simp] theorem blank_beta (f : ℂ → ℝ) : blank.beta f = fun _ => 0 := rfl

@[simp] theorem blank_cost : blank.cost = dirichlet 1 := by
  ext f z
  simp [Form.cost]
  rfl

theorem blank_local : blank.Local where
  aemeasurable _ _ _ _ := aemeasurable_const
  le _ f _ _ := Eventually.of_forall fun z => by simpa using MeshCosts.jac_nn f z
  natural := by simp

/-- Scalar identification. -/
class ScalarPrimitive : Prop where
  valid : blank.Valid

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]

omit [IsSurface S] [CompactSpace S] in
theorem blank_bill [MeasurableSpace S] (f : S → ℝ) :
    blank.bill id f = power f := by rw [Form.bill, blank_cost, power]

theorem due_real [MeasurableSpace S] [BorelSpace S] [ScalarPrimitive]
    {f : S → ℝ} (hf : Lip f) : due f = (power f).real univ := by
  rw [due, ← ScalarPrimitive.valid.closed f hf, blank_bill, Measure.real]

theorem porcelain [MeshCosts.Wash.{0}] [MeshCosts.Tablet.{0}] [Fresh]
    (rank : ∀ {s : Set ℂ} {u : ℂ → ℝ}, IsOpen s → LocallyLipschitzOn s u →
      ∀ᵐ z ∂volume.restrict s, mapJac u z = 0) :
    ScalarPrimitive := by
  let := Fresh.pure
  obtain ⟨B, hB⟩ := (MeshCosts.Tablet.wax ℝ).get
  refine ⟨blank_local, ?_⟩
  intro S _ _ _ _ _ _ u hu
  rw [← hB.closed u hu]
  congr 1
  have x := ((MeshCosts.Wash.bills blank_local).hasPasteId hu).1
  have y := ((MeshCosts.Wash.bills hB.toLocal).hasPasteId hu).1
  have patch (t : Tile S) (s : Set ℂ) (m : MeasurableSet s) (d : s ⊆ t.source) :
      blank.bill id u (t '' s) = B.bill id u (t '' s) := by
    refine (x t s d m (t.injOn.mono d)).trans ((lintegral_congr_ae ?_).trans
      (y t s d m (t.injOn.mono d)).symm)
    refine ae_mono (Measure.restrict_mono d le_rfl) ?_
    filter_upwards [rank t.open_source (hu t), hB.le t.open_source (hu t)] with z hz h
    rw [hz, abs_nonpos_iff] at h
    simp only [Form.cost, blank_beta, h]
  apply le_antisymm
  · exact measure_le_patches (fun z => ⟨(Tile.here z).toOpenPartialHomeomorph, Tile.mem_here z,
      fun s m d => (patch (Tile.here z) s m d).le⟩)
  · exact measure_le_patches (fun z => ⟨(Tile.here z).toOpenPartialHomeomorph, Tile.mem_here z,
      fun s m d => (patch (Tile.here z) s m d).ge⟩)

universe u

theorem priced [MeshCosts.Tablet.{u}] [MeshCosts.Wash.{u}]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {f : S → X} (hf : Lip f) :
    Priced f := by
  borelize S
  obtain ⟨B,hB⟩ := (MeshCosts.Tablet.wax X).get
  have := ((MeshCosts.Wash.bills hB.toLocal).hasPasteId hf).2
  exact ⟨hf.hold, by rw [← hB.closed f hf]; exact measure_ne_top _ _⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
