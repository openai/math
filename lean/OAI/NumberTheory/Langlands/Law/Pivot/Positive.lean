module

public import OAI.NumberTheory.Langlands.Law.Pivot.API

/-!
# A positive score toward covering PP lower bounds
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Pivot

variable [Serre.Available.{0}]

class Positive : Prop where
  gain {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [QLinear A] [AllLengths A] (hs : HasSeed A)
    {F G : AF C A} (v : Pivot F G)
    {a d} (low : v.Low a) (pos : 0 < d) (gap : d + d < a) :
    ∃ p ∈ fieldSet F G, d ≤ p v

end OAI.NumberTheory.Langlands.Law.Pivot
