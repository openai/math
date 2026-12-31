module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Cafe
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Cruise.Trip

/-!
# Positive-volume Ages
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}

def Sunlit (q : Fuel) {T : Theme I} (x : Yearly E T) (v : ∀ i, (x i).View)
    (d : Deck U) (A : T.Patch) {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    (r : I → Schedule c) : Prop :=
  ∀ {m}, A.OK d m → ∀ {g : Face}, g.Nonempty → d.Covers g →
    ∃ vol, (x.years v).Morning U d g m (x.buttons v) q.d (pages x m) (fares q r d.tray) vol ∧
        ∀ w, g.White w → 0 < vol (fun i => (w i : ℝ))

/-- Additional strengthening of Lights: days at both endpoints of a cable.
Use alongside Hearth. -/
structure HearthDay (q : Fuel) (V : UFrame J) (f : Face) (t : J → Terrain l y)
    {R : Theme J} (z : Yearly E R) (w : ∀ j, (z j).View) (B : R.Patch) : Prop where
  lights {d : Deck V} :
    d.Under f → Terrain.Season.In f t d.epoch → Sunlit q z w d B (fun j => (t j).sched)
  transfer {I : Type} {U : UFrame I} {T : Theme I} {x : Yearly E T}
      {v : ∀ i, (x i).View} {A : T.Patch} {r : I → Schedule S.clock} {d : Deck U}
      {b : U.Branch V} {k : T.Cable R} {u : ℝ} {h : Face} :
    (∀ i, (x i).Ready) → h ⊆ f → d.Under h → A.Fueled U q r →
    Entertains x v b z w k → k.Passage b d A B →
    Schedule.Briefing r b (fun j => (t j).sched) h u →
    Terrain.Season.After f b t d.epoch →
    Sunlit q x v d A r

lemma Plate.Cafe.day [CableKit] {P : Plate l E s} {q : Fuel}
    (c : P.Cafe q) (w : P.Warm q)
    {f} {t : I → Terrain l y} {e : I → ℝ}
    (season : Terrain.Season U f t) (wide : ∀ᶠ i in U.f, 1 ≤ e i) :
    HearthDay q U f t (P.actors I) (P.views e) (P.film.patch t) where
  lights u rows _ ok :=
    c.breakfast (fun _ => w.ready) u (w.hearth season wide).fueled ok
      (Cruise.unit_refuels c.docks season wide u ok rows)
  transfer xr k u fuel ent pass brief rows _ ok :=
    c.breakfast xr u fuel ok (Cruise.tour_refuels c.docks season wide xr k u ok ent pass brief rows)

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
