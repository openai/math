module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace OAI

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

/--
Change of variables `dν(f x)=w x dμ(x)` on `s`, in mass form on all measurable subsets.
The map is a measurable isomorphism onto its image; weight must be measurable on `s`.
-/
structure ChangeOfVariables {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) (s : Set X) (w : X → ℝ) : Prop where
  measurableSet : MeasurableSet s
  embedding : MeasurableEmbedding (s.domRestrict f)
  measurable : Measurable (s.domRestrict w)
  nonneg : ∀ x ∈ s, 0 ≤ w x
  mass : ∀ t ⊆ s, MeasurableSet t → ν (f '' t) = ∫⁻ x in t, ENNReal.ofReal (w x) ∂μ

end Yamabe.Manifolds

end

end

end OAI
