module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kitchen
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Restarts

/-! The kitchen as a kiln: both slots furnished, paying the scheduled volumes. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen
open Lander Author Mandate Iris Cuisine Quest
open Supply Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Lander.Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {V : Vox R p C} {x : Lander.Tape P V}
    [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {b : Album x U} {y : ℕ → S.QuakeShape}
    {a : Persona b y} {d : Dealer S} (k : a.Kitchen d)

include k

public lemma balance (i) : (a.cab.bare.lamp i).Balanced := by
  obtain ⟨_,u,-⟩ := k.ready.age
  exact u.lamp i

public lemma heat : Stamen.Hearth U a.cab.bare.lamp :=
  tendsto_const_nhds.congr fun i => (k.balance i).scale.symm

public lemma watts : Nonempty k.heat.setting.Watts :=
  ⟨fun i => (k.balance i).runs.some⟩

private lemma slot {i} {g : Face} (e : a.twin.face.onSlots {i} = g)
    (s : g.slots = {i})
    (h : Tide.Primed U b.run.buttons (fun _ => S.clock.totalDim) g a.m) :
    (a.twin.face.onSlots {i}).Nonempty ∧
    Stamen.Mantle ((station a.cab).onSlots {i}) a.cab.bare.lamp ∧
    Worthy ((station a.cab).onSlots {i}) a.cab.bare.lamp
      (Plate.volume a.site.t g) := by
  subst g
  obtain ⟨_,age⟩ := h.age
  have u := age.aboard
  refine ⟨age.nonempty, ⟨u.stock, u.furnished, u.positive⟩, ?_⟩
  have rr : Sponge.Restarts ((station a.cab).onSlots {i})
    (a.m.station U (a.twin.face.onSlots {i})) := rfl
  obtain ⟨_,m,n⟩ := k.playing.under
  have c := (k.caloric _ _ _ k.ci (.of_forall fun _ => k.playing.w)
    k.playing.ok m n (fun _ j => Finset.Subset.trans (Face.onSlots_subset ..)
      (k.playing.covers _ j)) s).worthy
  exact ⟨fun v => c.fits (rr.swell v), fun v => c.price (rr.swell v)⟩

public theorem kiln : Stamen.Kiln (station a.cab) {a.site.s.x} {a.site.s.y}
    a.cab.bare.lamp (Plate.volume a.site.t a.site.X) (Plate.volume a.site.t a.site.Y) := by
  have g := k.ready.good
  obtain ⟨n,l,v⟩ := k.slot g.fx g.left k.ready.l
  obtain ⟨m,r,w⟩ := k.slot g.fy g.right k.ready.r
  exact ⟨g.bisects rfl,n,m,rfl,l,r,v,w,fun z => (k.shines 1).fair.fits z⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen
