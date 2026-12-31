module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel.Boost
public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Exhibit
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Year
import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp

/-!
# Actor toolkit: price agreements, light, full exhibit depot
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Supply Dust Emission Costume
open scoped Ac

def broad (K : Ac.{0}) : WideA K := by
  refine' { allows := fun _ => True, .. }
  all_goals intros; trivial

instance (K : Ac.{0}) [Tensor K] : (broad K).TensorClosed := by
  constructor <;> simp [broad]

@[instance_reducible]
def bazaar {B : Bench} (s : Socket B) : Mirror.Depot s.palet where
  toShelf := s.full.shelf
  ink := broad _
  paid _ := True

lemma counter_socket {B : Bench} (s : Socket B) : s.palet.counter = s.eye.toll := by
  unfold Palet.counter Bench.Eye.toll
  congr
  funext _ _ f
  rw [Palet.cost_rank']
  rfl

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} (x : Costume E s)

lemma cost_actor (v : x.View) : (x.lamp v).cost = (x.socket v).palet.counter := by
  rw [counter_socket]
  unfold PIT.Lamp.cost Bench.Eye.toll
  congr
  funext _ _ f
  change (x.a.lamp v).short (x.B.F.map f) / (x.a.lamp v).unit = _
  rw [Armor.lamp_short, Armor.lamp_unit, div_one]


variable {x}

lemma chart_light {a : s.Record} (o : E.On) (z : x.Staffed) (n : a.tray.Names) :
    (x.chart a).mill.Light x.B.rank a.tray.badges := by
  intro H s
  exact (z.rank _).trans ((o.mill n).light H s)

variable {I : Type} {T : Theme I} (x : Yearly E T) (v : ∀ i, (x i).View)

abbrev counter (i) := ((x i).socket (v i)).palet.counter
abbrev pages (m : T.Records) := fun i => (x i).weave (m i)

lemma cost_counter (m : T.Records) :
    (fun i => ((x.years v).lamp m i).cost) = counter x v :=
  funext fun _ => cost_actor _ _

abbrev fares {Leg : Type} [Fintype Leg] {clk : ClockData Leg}
    (q : Fuel) (r : I → Schedule clk) (tray : I → Tray) :=
  fun i => q.rates (r i) (tray i)

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
