module

public import Mathlib.Topology.Instances.AddCircle.Real

namespace OAI

/-!
Arc torus annulus times the seam-crossing cylinder; fixed model and parameters for
the arc torus near the X band. Angle order matches A/B branch conventions.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.ArcTorus
open Set Filter Topology

/-- Arc torus tube coordinates `((p, t), (u, θ))`. `p, t` are area and angle coordinates
near the arc. `u, θ` are momentum and angle in the strip. -/
abbrev Coord := (ℝ × UnitAddCircle) × (ℝ × UnitAddCircle)

/-- Arc torus coordinates per ear, using the signed EAR-local parameter `p` and
parameter length `s` in the first pair. -/
abbrev ChartDomain := (ℝ × ℝ) × (ℝ × UnitAddCircle)

/-- The arc torus. -/
def axis : Set Coord := {z | z.1.1 = 0 ∧ z.2.1 = 0}

/-- Arc torus tube box. -/
def tubeDomain (r : ℝ) : Set Coord := {z | |z.1.1| < r ∧ |z.2.1| < r}

/-- Closure counterpart for belts. -/
def closedTubeDomain (r : ℝ) : Set Coord := {z | |z.1.1| ≤ r ∧ |z.2.1| ≤ r}

private theorem axis_eq :
    axis = ({0} ×ˢ univ) ×ˢ ({0} ×ˢ univ) := by
  ext
  simp [axis]

theorem axis_compact : IsCompact axis := by
  rw [axis_eq]
  exact (isCompact_singleton.prod isCompact_univ).prod
    (isCompact_singleton.prod isCompact_univ)

theorem axis_connected : IsPathConnected axis := by
  rw [axis_eq]
  exact ((isPathConnected_singleton _).prod isPathConnected_univ).prod
    ((isPathConnected_singleton _).prod isPathConnected_univ)

variable {r R : ℝ}

theorem tubeDomain_open (r : ℝ) : IsOpen (tubeDomain r) :=
  (isOpen_lt continuous_fst.fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.fst.abs continuous_const)

theorem closedTubeDomain_compact (r : ℝ) : IsCompact (closedTubeDomain r) := by
  rw [show closedTubeDomain r = (Icc (-r) r ×ˢ univ) ×ˢ (Icc (-r) r ×ˢ univ) by
        ext; simp [closedTubeDomain, abs_le]]
  exact (isCompact_Icc.prod isCompact_univ).prod
    (isCompact_Icc.prod isCompact_univ)

theorem axis_subset_tubeDomain (hr : 0 < r) : axis ⊆ tubeDomain r := by
  intro z hz
  simp [tubeDomain, hz.1, hz.2, hr]

theorem tubeDomain_mono (h : r ≤ R) : tubeDomain r ⊆ tubeDomain R :=
  fun _ hz => ⟨hz.1.trans_le h, hz.2.trans_le h⟩

theorem closedTubeDomain_subset (h : r < R) : closedTubeDomain r ⊆ tubeDomain R :=
  fun _ hz => ⟨hz.1.trans_lt h, hz.2.trans_lt h⟩

theorem tubeDomain_subset_closedTubeDomain (r : ℝ) : tubeDomain r ⊆ closedTubeDomain r :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

/-- Chart domain branch to arc cylinder; wraps ear parameter in the second branch. -/
def toTubeCoordinates (b : Bool) (z : ChartDomain) : Coord :=
  match b with
  | false => ((z.1.1, z.1.2), z.2)
  | true => ((-z.1.1, ((1 / 2 - z.1.2 : ℝ) : UnitAddCircle)), z.2)

theorem toTubeCoordinates_snd (b : Bool) (z : ChartDomain) :
    (toTubeCoordinates b z).2 = z.2 := by cases b <;> rfl

theorem toTubeCoordinates_abs (b : Bool) (z : ChartDomain) :
    |(toTubeCoordinates b z).1.1| = |z.1.1| := by
  cases b
  · rfl
  · exact abs_neg _

theorem toTubeCoordinates_tubeDomain (b : Bool) (z : ChartDomain) :
    toTubeCoordinates b z ∈ tubeDomain r ↔ |z.1.1| < r ∧ |z.2.1| < r := by
  simp only [tubeDomain, mem_ofPred, toTubeCoordinates_abs, toTubeCoordinates_snd]

theorem toTubeCoordinates_axis (b : Bool) (z : ChartDomain) :
    toTubeCoordinates b z ∈ axis ↔ z.1.1 = 0 ∧ z.2.1 = 0 := by
  cases b
  · rfl
  · exact and_congr neg_eq_zero Iff.rfl

theorem exists_toTubeCoordinates (z : Coord) :
    ∃ b y, toTubeCoordinates b y = z ∧ |y.1.2| ≤ 1 / 4 := by
  obtain ⟨⟨p, t⟩, c⟩ := z
  obtain ⟨s, ⟨hs₁, hs₂⟩, rfl⟩ := show t ∈ _ from
    (AddCircle.coe_image_Icc_eq (1 : ℝ) (-(1 / 4))) ▸ (mem_univ t)
  rcases le_total s (1 / 4) with hs | hs
  · exact ⟨false, ((p, s), c), rfl, abs_le.mpr ⟨hs₁, hs⟩⟩
  · refine ⟨true, ((-p, 1 / 2 - s), c), ?_, ?_⟩
    · simp [toTubeCoordinates]
    · simpa only [abs_le] using
        (show -(1 / 4) ≤ 1 / 2 - s ∧ 1 / 2 - s ≤ 1 / 4 by constructor <;> linarith)

end Yamabe.Surgery.ArcTorus

end

end

end OAI
