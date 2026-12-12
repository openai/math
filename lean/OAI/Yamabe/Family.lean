module

public import Mathlib
public import OAI.Yamabe.Invariant
import OAI.Yamabe.UniformBounds
import OAI.Yamabe.DiffeomorphismClasses

open scoped Manifold ContDiff

namespace OAI.Yamabe

/-- There are infinitely many pairwise nondiffeomorphic exotic four-spheres and a
common constant `c > 0` such that every smooth metric on each sphere satisfies
`‖R⁻‖₂ ≥ c` and each Yamabe invariant lies in `[-8√2π, -c]`. -/
public theorem family :
  ∃ c : ℝ, 0 < c ∧
  ∃ (X : ℕ → Type)
    (_ : ∀ i, TopologicalSpace (X i))
    (_ : ∀ i, ChartedSpace Coord4 (X i))
    (_ : ∀ i, IsManifold (𝓡 4) ∞ (X i))
    (_ : ∀ i, MeasurableSpace (X i))
    (_ : ∀ i, BorelSpace (X i)),
    (∀ i, ExoticFourSphere (X i) ∧ YamabeBounds (X i) c) ∧
    ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₘ⟮𝓡 4, 𝓡 4⟯ X j) := by
  obtain ⟨c, pos, all⟩ := uniform_yamabe_bounds
  obtain ⟨f, _, _, distinct⟩ := exists_pairwise_nondiffeomorphic_subsequence
  exact ⟨c, pos, fun i ↦ Surgery.filling (f i),
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun i ↦ ⟨(filling_is_calibrated_and_exotic (f i)).2.2, all (f i)⟩, distinct⟩

end OAI.Yamabe
