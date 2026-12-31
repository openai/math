module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.CostumeTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Briefing

/-!
# Hearth licenses

Deckwise API for Era transfers whose last step goes directly to an actual
terminal run. We track precisely where climates are required, allowing
restricted tempo bands on noncompact stages.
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

/-- Age claim at a single deck (possibly restricted tempos). -/
def Lights (q : Fuel) {T : Theme I} (x : Yearly E T) (v : ∀ i, (x i).View)
    (d : Deck U) (A : T.Patch) : Prop :=
  ∀ {m}, A.OK d m → ∀ {g : Face}, g.Nonempty → d.Covers g →
    (x.years v).Age U (x.buttons v) (fun _ => q.d) d g m

/-- The reels of a cable are permitted at most years. -/
def Entertains {T : Theme I} {R : Theme J} (x : Yearly E T) (v : ∀ i, (x i).View)
    (b : U.Branch V) (z : Yearly E R) (w : ∀ j, (z j).View) (k : T.Cable R) : Prop :=
  ∀ᶠ i in U.f, ∃ g : (x i).Tour (v i) z w,
    g.reel = k.line i ∧ g.Permit (b.over i)

/-- Hearth at a seasonal target. Transfers use the first source epoch,
not a target epoch obtained by synchronizing. -/
structure Hearth (q : Fuel) (V : UFrame J) (f : Face) (t : J → Terrain l y)
    {R : Theme J} (z : Yearly E R) (w : ∀ j, (z j).View) (B : R.Patch) : Prop where
  fueled : B.Fueled V q (fun j => (t j).sched)
  can {d : Deck V} : d.Under f →
    (∀ c ∈ d, Terrain.Season.In f t c.tempo.regime.lo) → Agenda.Can B.agenda d
  lights {d : Deck V} :
    d.Under f → Terrain.Season.In f t d.epoch → Lights q z w d B
  transfer {I : Type} {U : UFrame I} {T : Theme I} {x : Yearly E T}
      {v : ∀ i, (x i).View} {A : T.Patch} {r : I → Schedule S.clock} {d : Deck U}
      {b : U.Branch V} {k : T.Cable R} {u : ℝ} {h : Face} :
    (∀ i, (x i).Ready) → h ⊆ f → d.Under h → A.Fueled U q r →
    Entertains x v b z w k → k.Passage b d A B →
    Schedule.Briefing r b (fun j => (t j).sched) h u →
    Terrain.Season.After f b t d.epoch →
    Lights q x v d A

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
