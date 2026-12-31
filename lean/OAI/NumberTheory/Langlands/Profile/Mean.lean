module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.HilbRepDefs

/-!
# Mean operator of a profile

Convention as in fc:ht:HS (Paper 2): unitary **right** action integrated against
the associated signal, i.e., multiply by the square root of the degree factor.
Here our representations take the opposite convention, a left action.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (p : Profile G) (V : HilbRep (TimeGroup G))

/-- Normalization in fc:ht:HS: sum against the **signal** associated to the profile.
Satisfies `mean_apply`. -/
def mean : V →L[ℂ] V :=
  Classical.epsilon fun T =>
    ∀ x : V, T x = ∫ z, p.signal z • V.ρ z⁻¹ x ∂kappa G

end OAI.NumberTheory.Langlands.Profile
