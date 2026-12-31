module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Bolster
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Canon
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pressing
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Shines
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

/-!
# Previewing booths in an active year

Preview criterion at any active year:
* ready: the year's machine can work at the two panel groups;
* shines: the Recipe for this aperture prints the mixed assemblies
  seen through the Era Quest;
* valid: postings for the unary moves;
* warm, stage, poise, caps: booster inputs, see `Boost` etc.
Together these suffice to control renewal action and spread on that Recipe,
including the pair capacities, crossings and the auxiliary asymptotic rate experiment.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sleeve

open PIT Supply
open Cuisine Mandate Lander Author

class Imprimatur [Serre.Available.{0}] : Prop where
  bolster
    {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
    {I : Type} {U : UFrame I}
    {A : Ac.{0}} [Tensor A] {E : Costumer A} {s : Script} {T : Lander.Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Lander.Tape T D} {b : Album x U}
    {a : Year b P} {c : Census}
    {g : Sovereign} {h : ℚ} {sh : Quest.CurtainFor a.cab}
    {e : Staff (b.run.years.machine a.m)} {m : Boost P} {J : UFrame ℕ} {z : Slate a.cab}
    (era : a.Active c g)
    (ready : Tide.Ready U b.run.buttons (fun _ => S.clock.totalDim) ⟨P.s.x, P.s.y, P.X, P.Y⟩ a.m)
    (pos : 0 < h)
    (shines : Quest.Shines a.cab sh h)
    (valid : e.Valid U)
    (warm : m.Warm J z sh)
    (stage : m.Staged J c g)
    (poise : m.Poised J z c g h (press a.cab e))
    (caps : Boost.Caps J z sh c g h (press a.cab e)) :
    m.Bolster J z (Quest.recipe a.cab sh h)

end OAI.NumberTheory.Langlands.LatticeModifications.Sleeve
