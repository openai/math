module

public import OAI.NumberTheory.Langlands.Search.Output
import OAI.NumberTheory.Langlands.Search.Upper.Receipt
import OAI.NumberTheory.Langlands.Search.Upper.Propagation
import OAI.NumberTheory.Langlands.Search.Upper.EstimatesProof
import OAI.NumberTheory.Langlands.Search.ScanClosure
import OAI.NumberTheory.Langlands.Search.LiftClosure

namespace OAI.NumberTheory.Langlands.Search

public theorem upperResults : UpperResults := by
  have := scanResults
  have := liftResults
  have := Upper.estimates
  constructor
  intro I d L _ _ _ S _ _ _ H h x input
  exact Upper.receipt (Upper.chronicle input)

end OAI.NumberTheory.Langlands.Search
