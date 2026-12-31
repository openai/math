module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year

/-!
# Starting the year

The purely local conditions (on the terrain, spire, pose bookings)
starting the process toward year activation. If the stage is warm, the
agenda is old enough to pose for a photograph.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open Lander Author
open scoped Ac

variable {I : Type} {U : UFrame I}
  {A : Ac.{0}} [Tensor A] {E : Costumer A} {s : Script} {T : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape T D} {b : Album x U}

namespace Year

structure Live (a : Year b P) : Prop extends a.Current where
  ci : U.CI
  covers : a.d.Covers P.F

open Filter
namespace Live

variable {a : Year b P} (h : a.Live)

include h
variable (warm : T.Warm (b.H.ore S))
include warm

lemma age {G : Face} (ne : G.Nonempty) (sub : G ⊆ P.F) :
    b.run.years.Age U b.run.buttons (fun _ => S.clock.totalDim) a.d G a.m := by
  obtain ⟨_,b',_⟩ := h.clear
  have t := b'.fits
  have winter : Terrain.Season U _ a.still.shot.T :=
    ⟨.of_forall fun _ => t,_,t,t.legal.climate (.of_forall fun _ => rfl)⟩
  exact (warm.hearth (e := b.run.d) winter (.of_forall fun _ => h.w)).lights
    b'.booked.under b'.booked.winter b'.booked.ok ne (fun c hc => sub.trans (h.covers c hc))

lemma side (d : Bool) :
    b.run.years.Age U b.run.buttons (fun _ => S.clock.totalDim) a.d (P.side d) a.m :=
  h.age warm
    (by cases d; exact ⟨_,P.i.2⟩; exact ⟨_,P.j.2⟩)
    (by cases d; exact Finset.subset_union_left; exact Finset.subset_union_right)

end Live
end Year
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
