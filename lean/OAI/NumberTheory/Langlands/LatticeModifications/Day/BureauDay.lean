module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Bureau
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.Day.GalaDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.EmpireDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.StandDay

/-!
# Bureau commissioning
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter ArithmeticShtukas.UV
open scoped AG.Concrete Concrete

theorem bureau [DayKit] :
    ∀ᶠ t in daytime, Bureau t.W t.d := by
  filter_upwards [gala, ecology, empire, uvStand] with t g h e s
  refine ⟨g, ?_, ?_⟩
  · intro p hp i l _ d
    exact (e p hp i l (h.warranty _ hp i l) d).gate.pavilion
  · intro p i l _ _ U _ x w d ρ hp lic lim pos tag
    have hw := h.warranty _ hp i l
    have top : Oasis.Running U w := lim.eventually (eventually_ge_atTop 1)
    have fest := ((e p hp i l hw d).gate.opens lic).festival top
    refine ⟨fest.ready, fun side => (fest.crew side).runs, ?_⟩
    exact ⟨_, s p hp i l hw d ρ lic lim pos tag⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
