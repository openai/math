module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Hearth
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Locker
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

/-!
# Actual plate and warmth
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}

structure Plate (l : S.Scope p) (E : Costumer K) (s : Script) where
  actor : Costume E s
  win : Window actor.a
  ask {y} : Terrain l y → s.Request

namespace Plate

variable (P : Plate l E s)

abbrev film : Rush.Film l K s where
  year e := P.actor.year (P.win.view e)
  ask := P.ask

abbrev actors (I : Type) : Yearly E (s.theme I) := fun _ => P.actor

abbrev views (e : I → ℝ) : ∀ i, (P.actors I i).View :=
  fun i => P.win.view (e i)

abbrev buttons (e : I → ℝ) : (P.film.years e).Buttons :=
  (P.actors I).buttons (P.views e)

structure Warm (q : Fuel) : Prop where
  costumer : E.On
  ready : P.actor.Ready
  hearth {y} {I : Type} {U : UFrame I} {f} {T : I → Terrain l y} {e : I → ℝ} :
    Terrain.Season U f T → (∀ᶠ i in U.f, 1 ≤ e i) →
    Hearth q U f T (P.actors I) (P.views e) (P.film.patch T)

end Plate
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
