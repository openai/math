module

public import OAI.NumberTheory.Langlands.LatticeModifications.CostumeCore
public import OAI.NumberTheory.Langlands.Spigot.SpigotMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn

/-!
# Costumed years

The station scenery on bare years (including mint-money syntax).
The button policy emits sparks from ambient coupons; thus it also
works for specialized payment via the ambient page. For horizontal
year enlargement they can be reissued without any change. Across
a step or lag, the coupon can be chosen in the earlier year and
re-emitted in the later family (thanks to `Costumer` being static).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Dust PIT Emission
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}

namespace Costume
variable (x : Costume E S)

structure Ready : Prop extends x.Staffed where
  valid a : a.Sound → (x.chart a).Valid a.tray.badges
  flat a : a.Sound → (x.weave a).Flat a.tray.badges
  firm a : a.Sound → ∀ v, (x.weave a).Firm a.tray.badges (x.eye v).toll
  agrees {a b : S.Record} :
    a.Sound → b.Sound → b.Enlarges a →
      Chart.Agrees a.tray.badges (x.chart a) (x.chart b)

abbrev gear (a : S.Record) := (x.chart a).gear a.tray

abbrev lamp (v : x.View) : Lamp x.B where
  H := (x.socket v).H
  eye := x.eye v
  τ := 0
  factor := 1
  pos := zero_lt_one


@[instance_reducible]
def year (v : x.View) : Year K S where
  bench := x.B
  gear := x.gear
  rolesSeed := seedRoles
  rolesTest := testRoles
  regionSeed := x.seed
  regionTest := x.test
  stampAux := x.stampAux
  lamp := x.lamp v
  wires := x.wire

end Costume

abbrev Costumer.currency (E : Costumer K) (T : Tray) (A : Tokens) :=
  (E.mill T).b.v (T.base A)

namespace Costume

variable (x : Costume E S) (a : S.Record)

abbrev bill (A : Tokens) := (x.chart a).bill a.tray A

abbrev issue {A : Tokens} (v : Spigot (E.currency a.tray A)) : (x.gear a).Mover A :=
  (v.map x.wire.toSTFun).post (x.bill a A)

def mint : ButtonPass (x.gear a) :=
  fun A w => A.Plain ∧ ∃ v, v.Rotor E.rank ∧ x.issue a v = w

def buttons (v : x.View) : (x.year v).Buttons := x.mint

namespace Yearly

variable {I : Type} {T : Theme I}
variable (y : Yearly E T) (w : ∀ i, (y i).View)

abbrev years : Years K T := fun i => (y i).year (w i)

abbrev buttons : (y.years w).Buttons := fun i => (y i).buttons (w i)

end Yearly
end Costume
end OAI.NumberTheory.Langlands.LatticeModifications
