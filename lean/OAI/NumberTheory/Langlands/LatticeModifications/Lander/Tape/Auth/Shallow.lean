module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Excursion
import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Cruise.Trip

/-!
# Reducing house licenses to year docks and the stove
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open CategoryTheory.Langlands
open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

namespace Tape.Auth

variable {P : Plate l E s} {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  {d : Deck U} {f : Face} {t : I → Terrain l y}

lemma can (a : x.Auth H) (u : d.Under f)
    (rows : ∀ c ∈ d, Terrain.Season.In f t c.tempo.regime.lo) :
    Agenda.Can (P.film.patch t).agenda d := by
  intro d' s n
  have u' := u.subset s n
  filter_upwards [u'.race_on, rows _ (s (u'.valid.first_mem n))] with i r h
  have := r.1
  exact a.works h r.2

lemma fueled (a : x.Auth H) :
    (P.film.patch t).Fueled U (H.ore S) (fun i => (t i).sched) :=
  .of_forall fun _ => a.scale _

lemma house_of [CableKit] (a : x.Auth H) (docks : P.Docks)
    (i : P.Ignitor (H.ore S)) : P.House (H.ore S) where
  costumer := a.costumer
  ready := a.ready
  hearth season wide := {
    fueled := a.fueled
    can := a.can
    lights u rows _ ok := i.ignites (fun _ => a.ready) u a.fueled ok
      (Cruise.unit_refuels docks season wide u ok rows)
    transfer ready sub u fuel ent pass brief rows _ ok := i.ignites ready u fuel ok
      (Cruise.tour_refuels docks season wide ready sub u ok ent pass brief rows)
  }
  toIgnitor := i

end Tape.Auth
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
