module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.API
import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Proof
import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.PackingClosure

/-! Sparse incidence closure. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse

public theorem sparse (hi : Incidence.IncidenceTheorem) : Theorem := by
  have := packingAPI
  exact of_incidence hi

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse
