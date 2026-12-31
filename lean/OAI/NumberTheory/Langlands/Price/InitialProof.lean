module

public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.Price.PivotArc

/-!
# Initial estimate corollaries
-/

namespace OAI.NumberTheory.Langlands.Price

public theorem initialAPI_closed : InitialAPI where
  laws p i j :=
    let h := i.toVertical p j
    { mass := h.mass
      low := fun hz y x _ _ l => by simpa using h.horizontal hz y x l
      high := fun hz y x _ _ l => by simpa using (h.horizontal hz y x).high l
      disp := h.disp
      close := h.close_small }

end OAI.NumberTheory.Langlands.Price
