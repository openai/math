module

public import OAI.NumberTheory.Langlands.LawObservations

public section

namespace OAI.NumberTheory.Langlands.Law

variable {A C D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]

theorem observeBi_post_one {j : AF D E} (hj : j.Scales 1) (H : BiAF C A D) :
    observeBi (H.post j) = observeBi H := by
  funext t
  rw [observeBi_post H hj, one_mul]

end OAI.NumberTheory.Langlands.Law
