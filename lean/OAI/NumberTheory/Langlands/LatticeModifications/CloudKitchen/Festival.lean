module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate

/-!
# Festivals

Menu at enlarged trays, via tours.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open Supply Filter Costume Lander

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}

structure Festival (P : Plate l E s) (q : Fuel) : Prop where
  menu {I J : Type} {U : UFrame I} {V : UFrame J}
    {T : Theme I} {x : Yearly E T} {v : ∀ i, (x i).View}
    {A : T.Patch} {D : Deck U} {b : U.Branch V} {k : T.Cable (s.theme J)}
    {r : I → Schedule S.clock}
    {y} {t : J → Terrain l y} {e : J → ℝ} {f h : Face} {u : ℝ} :
    (∀ i, Tall (x i) (v i)) →
    D.Under h → A.Fueled U q r → Agenda.Can A.agenda D →
    Entertains x v b (P.actors J) (P.views e) k →
    k.Passage b D A (P.film.patch t) →
    (∀ᶠ j in V.f, 1 ≤ e j) →
    h ⊆ f → Terrain.Season V f t →
    Schedule.Briefing r b (fun j => (t j).sched) h u →
    Terrain.Season.After f b t D.epoch →
    Menu x v q.d A D (fares q r D.tray)

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
