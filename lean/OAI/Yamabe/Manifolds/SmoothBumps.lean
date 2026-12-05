module

public import OAI.Yamabe.Manifolds.Space.Smoothness

namespace OAI

/-!
# Spaces admitting smooth bump functions
-/

@[expose] public section
open Set Filter Topology

namespace Yamabe.Manifolds

/-- A space admitting smooth point bump functions of class $C^n$ with
arbitrarily small support.

Used to build partitions of unity (`partitionOfUnity`) and smooth separators (`cutoff`)
on a Lindelöf space. -/
class HasSmoothBumps (n : ℕ∞) (X : Type*) [outParam (TopologicalSpace X)] [outParam (Space X)] :
    Prop where
  bump {x : X} {s : Set X} : s ∈ 𝓝 x →
    ∃ f : X → ℝ, Smooth n f ∧ tsupport f ⊆ s ∧
      f =ᶠ[𝓝 x] (fun _ ↦ 1) ∧ (∀ z, f z ∈ Icc 0 1)

end Yamabe.Manifolds

end

end OAI
