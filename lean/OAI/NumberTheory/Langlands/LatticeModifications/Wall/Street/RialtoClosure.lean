module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.RialtoAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Festival
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.SchemeFpqc

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

public theorem api {R : Roster} (S : Shape R) [R.Valid] : API S := by
  have := AG.chartedAPI R.k
  have := Rialto.CourtAPI.proved
  refine festival fun c => ?_
  have := (c.profile.cast_court c.a R.k).qp
  infer_instance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
