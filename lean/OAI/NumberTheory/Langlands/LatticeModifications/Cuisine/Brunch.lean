module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Salad
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Toss
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CostGap

/-! Salad matcher in primed era. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
open PIT Supply Emission Tide

variable {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I} {x : Years K T}
  {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : T.Records}
variable [Serre.Available.{0}] [OpenWater] [HarborCore]

lemma era_salad (h : Primed U p s F m) {vol}
    (cal : Calories (m.station U F) (x.lamp m) vol) :
    Salad (m.station U F) (x.lamp m) vol :=
  have g := h.age.choose_spec.aboard
  cal.salad g.wealth (HarborCore.reckon g.sail.anchor) (fun i => (h.balance i).value)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
