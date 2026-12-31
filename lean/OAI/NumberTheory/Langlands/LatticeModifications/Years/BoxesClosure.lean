module

public import OAI.NumberTheory.Langlands.LatticeModifications.Years.SaleAPI.Sale
import OAI.NumberTheory.Langlands.LatticeModifications.Years.Festival
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Closure

/-!
# Years API activation
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Years

universe u

public theorem saleAPI : SaleAPI.{u} := by
  exact @sale Lucent.priceClosed Lucent.lampClosed

end OAI.NumberTheory.Langlands.LatticeModifications.Years
