module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Rectangle inequalities

Paper 2 `fc:O8:rectangle` and `fc:contact:eq3`.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve
open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

def FirstRect (X P E : Profile G) : Prop :=
  ∀ u x : TimeGroup G, 0 < X x → 0 < E (u * x) →
    E (u * x) + X x / scale u ≤ P u

def SecondRect (X P E : Profile G) : Prop :=
  ∀ u x : TimeGroup G, 0 < X x → 0 < P u →
    P u + X x / scale u ≤ E (u * x)

end OAI.NumberTheory.Langlands.FundamentalCurve
