module

public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
public import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Bundle.GramLocal
import OAI.Yamabe.Manifolds.Bundle.ConvexSections
import OAI.Yamabe.Manifolds.BundleTangentRegularity

namespace OAI

/-!
Metrics exist on finite-dimensional vector bundles on smooth-bump Lindelöf spaces.
In particular on their tangent bundles.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds

open Set
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X E : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞}

namespace Bundle

variable {P : VectorBundle X E} {s : Set X} [HasSmoothBumps n X]

lemma RegularOn.exists_smoothFiberMetricOn [LindelofSpace s] (hp : P.RegularOn n s) :
    ∃ g, P.SmoothFiberMetricOn n g s := by
  simp only [smoothFiberMetricOn_iff]
  obtain ⟨g, hg⟩ := exists_isGram E
  refine hp.gram.exists_smoothSectionOn_mem_convex (fun _ _ ↦ IsGram.convex E) (fun x _ ↦ ?_)
  have hx := P.smoothFiberMetricWithin_frame_apply (n := n) (x := x) (s := s) hg
  exact ⟨_, hx.smoothSectionWithin, hx.eventually_isGram⟩

lemma Regular.exists_smoothFiberMetric [LindelofSpace X] (hp : P.Regular n) :
    ∃ g, P.SmoothFiberMetric n g := by
  have : LindelofSpace (univ : Set X) := isLindelof_iff_lindelofSpace.mp isLindelof_univ
  have hp' : P.RegularOn n univ := fun x _ ↦ hp x
  obtain ⟨g, hg⟩ := hp'.exists_smoothFiberMetricOn
  exact ⟨g, fun x ↦ hg x trivial⟩

end Bundle

variable (X n) [Model X E] [Unparameterized X] [RegularSpace X] [LindelofSpace X]

lemma Riemannian.exists_smoothMetric [RegularModel X (n + 1)] : ∃ g :
    Riemannian X, g.SmoothMetric n := by
  have : RegularModel X n := reg_of_le (show n ≤ n + 1 from le_self_add)
  exact (regular_tangentBundle X).exists_smoothFiberMetric

lemma Riemannian.exists_smoothMetric_zero [h : RegularModel X 1] : ∃ g :
    Riemannian X, g.SmoothMetric 0 := by
  have : RegularModel X (0 + 1) := by rwa [zero_add]
  exact Riemannian.exists_smoothMetric X 0

lemma Riemannian.exists_smoothMetric_top [h : RegularModel X ⊤] : ∃ g :
    Riemannian X, g.SmoothMetric ⊤ :=
  Riemannian.exists_smoothMetric X ⊤

end Yamabe.Manifolds

end

end

end OAI
