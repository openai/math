module

public import OAI.NumberTheory.Langlands.Fare
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Probe.Single
public import OAI.NumberTheory.Langlands.Price.PolyDef

/-!
# Unary RF: probe fare tends to the fare at the evaluation
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open DG Filter Topology

class RFAPI [PricingAPI] : Prop where
  limit {C : DGCat.{0}} [Stable C] (d : ℕ) (P : {p : Price C.triCat // p.Complete})
    (x : ℚ) (X) :
    Tendsto (fun z : ℂ => (price (one d) P (pt z)).fare X) (𝓝[Price.uhp] (-↑x))
      (𝓝 (P.val.fare ((tests ℚ (one d) C (pt x)).obj X)))

end OAI.NumberTheory.Langlands.Probe
