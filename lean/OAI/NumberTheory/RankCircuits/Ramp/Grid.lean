module
-- OAI.NumberTheory.EllipticRank: Sample interface after smoothing estimate. Ramp.Sample obsolete.

public import OAI.NumberTheory.RankCircuits.Ramp.Geometry
public import OAI.NumberTheory.RankCircuits.Ramp.Clock

/-!
Probe offsets up to a calibration length, on the Ramp mesh.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous

@[internal] def tick (i : ℕˢ) : ℝˢ := i * mesh

theorem tick_zero : tick 0 = 0 := by unfold tick; cash
theorem tick_one : tick 1 = mesh := by unfold tick; cash
theorem tick_succ (i : ℕˢ) : tick (i+1) = tick i + mesh := by unfold tick; cash
theorem tick_nonneg (i) : 0 ≤ tick i := by unfold tick; cash [mesh_pos]

theorem tick_le (i j) : tick i ≤ tick j ↔ i ≤ j := by
  unfold tick; constructor <;> intro <;> cash [mesh_pos]

/-- Number of steps to the macro calibration offset. -/
def count : ℕˢ := hnfloor (U^800 / mesh)

def reach : ℝˢ := tick count

theorem reach_spec : reach ≤ U^800 ∧ U^800 < reach + mesh := by
  have : 0 < U^800 := by trop
  unfold reach tick count; constructor <;> cash [mesh_pos]

@[trop_trigger reach] theorem reach_bound : U^800/2 ≤ reach ∧ reach ≤ U^800 := by
  trop [reach_spec]

@[trop_trigger NSA.hnatCast] theorem count_time :
    (count : ℝˢ) * mesh = reach := rfl

theorem count_pos : 0 < count := by
  have : (0:ℝˢ) < count := by trop
  cash

theorem tick_bound {i} (hi : i ≤ count) : tick i ≤ reach := (tick_le ..).mpr hi

theorem tick_exists {z : ℝˢ} (p : 0 ≤ z) (b : z ≤ reach) :
    ∃ i ≤ count, tick i ≤ z ∧ z ≤ tick i + mesh := by
  let i := hnfloor (z/mesh)
  have h : tick i ≤ z ∧ z ≤ tick i + mesh := by
    unfold tick; constructor <;> cash [mesh_pos]
  exact ⟨i,(tick_le ..).mp (h.1.trans b), h⟩

@[internal] def pickTick (z : ℝˢ) : HFin (count+1) :=
  ★[m := mesh, c := count](⟨min ⌊z/m⌋₊ c, by omega⟩)

theorem pick_eq {z : ℝˢ} (p : 0 ≤ z) (b : z ≤ reach) :
    hval (pickTick z) ≤ count ∧ tick (hval (pickTick z)) ≤ z ∧
    z < tick (hval (pickTick z)) + mesh ∧ hval (pickTick z) = hnfloor (z/mesh) := by
  have h : hnfloor (z/mesh) ≤ count :=
    (tick_le ..).mp (le_trans (by unfold tick; cash [mesh_pos]) b)
  rw [show hval (pickTick z) = hnfloor (z/mesh) by standardize with h; exact min_eq_left h]
  unfold tick
  exact ⟨h,by cash [mesh_pos],by cash [mesh_pos],rfl⟩

/-- Local defect-root tolerance. -/
@[trop_unfold] def fault : ℝˢ := 40 * mesh^2 / span

variable {g : Scale} {A : Arena g}

structure Sample (V : A.Obj) where
  curve : ℝˢ → V.Pt
  legal_curve : Legal curve
  big : g.Mod (Q 1000)
  start : ((curve 0).d (curve mesh)).val ≼ mesh
  local_bound (i) (p : i+1 < count) :
    Polygon.defect (curve (tick i)) (curve (tick (i+1))) (curve (tick (i+1+1))) ≤
      g.res fault ^ 2

attribute [legal] Sample.legal_curve

variable {V : A.Obj} (s : Sample V)

namespace Sample

def path (i) := s.curve (tick i)

@[legal] theorem legal_path : Legal s.path := by unfold path; legal

theorem path_zero : s.path 0 = s.curve 0 := by rw [path,tick_zero]
theorem path_count : s.path count = s.curve reach := rfl

include s in
theorem steps_mod {i} (hi : i ≤ count) : g.Mod i := by
  have : (0:ℝˢ) ≤ i ∧ (i : ℝˢ) ≤ count := ⟨by cash,by cash⟩
  trop [s.big]

include s in
theorem fault_pos : 0 ≤ g.res fault := by rtrop [s.big]

theorem path_bound (i) (h : i+1 < count) :
    Polygon.defect (s.path i) (s.path (i+1)) (s.path (i+1+1)) ≤ g.res fault ^ 2 := by
  exact s.local_bound i h

end Sample

end OAI.NumberTheory.RankCircuits.Ramp
