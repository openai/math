module

public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
import OAI.NumberTheory.Langlands.LatticeModifications.Socket.SocketPower
import OAI.CategoryTheory.Langlands.DenseClosure

/-!
# Lighting all views

Helper for W2 authentication.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.TokensMS

open CategoryTheory.Langlands

public theorem iridescent (A : Armor) (v : A.View) (h : Spigot.Supply A.B.rank) :
    (A.lamp v).Full := by
  have := actionRealization.{0}
  exact {
    toGood := A.lamp_good v
    supply := h
    spread := A.spread
    runs := ⟨((A.socket v).exists_power (A.backlit v)).choose⟩
    roof := (A.backlit v).cover
  }

end OAI.NumberTheory.Langlands.LatticeModifications.TokensMS
