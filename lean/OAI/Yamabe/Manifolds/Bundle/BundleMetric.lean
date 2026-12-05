module

public import OAI.Yamabe.Manifolds.Gram.Forms
public import OAI.Yamabe.Manifolds.Bundle.VectorBundle

namespace OAI

/-! A metric on a vector bundle is represented by a field of bilinear forms.
Local metric hypotheses are bundled in the predicate `P.SmoothFiberMetricWithin n g s x`: a section
of `P.gram` of regularity n within s at x, which is a metric near x within s
(and at x itself, even if x ∉ s). -/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace Yamabe.Manifolds.Bundle

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev gram (P : VectorBundle X E) : VectorBundle X (Gram E) :=
  P.hom (P.hom (1 : VectorBundle X ℝ))

variable [TopologicalSpace X] [Space X]

def SmoothFiberMetricWithin (P : VectorBundle X E) (n : ℕ∞) (g : X → Gram E) (s : Set X)
    (x : X) : Prop :=
  P.gram.SmoothSectionWithin n g s x ∧ ∀ᶠ y in 𝓝[insert x s] x, IsGram (g y)

def SmoothFiberMetricAt (P : VectorBundle X E) (n : ℕ∞) (g : X → Gram E) (x : X) : Prop :=
  P.SmoothFiberMetricWithin n g univ x

def SmoothFiberMetricOn (P : VectorBundle X E) (n : ℕ∞) (g : X → Gram E) (s : Set X) : Prop :=
  ∀ x ∈ s, P.SmoothFiberMetricWithin n g s x

def SmoothFiberMetric (P : VectorBundle X E) (n : ℕ∞) (g : X → Gram E) : Prop :=
  ∀ x, P.SmoothFiberMetricAt n g x

attribute [jet_goal g] SmoothFiberMetricWithin
attribute [jet_abbrev] SmoothFiberMetricAt SmoothFiberMetricOn SmoothFiberMetric

end Yamabe.Manifolds.Bundle

end

end

end OAI
