module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Start
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.ULaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year.Live.Dawn
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-!
# The unary program of a year

Here we already get the unary approval layer and warming of the cab from
the simple assumptions for year aging, independently of choosing a plot.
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

structure Matinee (a : Year b P) (c : Census) : Prop extends a.Live where
  age {G : Face} : G.Nonempty → G ⊆ P.F →
    b.run.years.Age U b.run.buttons (fun _ => S.clock.totalDim) a.d G a.m
  grant (H : Head P) : H.Good c → a.Grant H

variable {a : Year b P} {c : Census}

namespace Matinee

variable (h : a.Matinee c)
include h

lemma joint :
    b.run.years.Age U b.run.buttons (fun _ => S.clock.totalDim) a.d P.F a.m :=
  h.age ⟨_,P.i'.2⟩ Finset.Subset.rfl

lemma valid : (Job.year b.run.years a.m).Valid U :=
  let q := h.joint.basic
  ⟨q.bank,q.roles,q.exterior_bank,q.exterior_roles⟩

lemma start : a.cab.Start c where
  good := h.good
  ci := h.ci
  awake := a.van.awake h.joint
  wealth := h.joint.aboard.toFoundation.wealth
  job := ⟨_,h.valid⟩
  chest H g := (h.grant H g).chest

end Matinee

lemma Live.matinee [UnaryLaw] [Bunker.EstateAPI l.ground]
    (h : a.Live) (warm : T.Warm (b.H.ore S)) (folio : b.Folio (c.emblem l)) :
    a.Matinee c where
  toLive := h
  age := h.age warm
  grant _ g :=
    Approved.grant ⟨h.toCurrent,h.ci,fun d => ⟨_,_,h.side warm d,rfl⟩,
      folio,g.lit h.good⟩

end Year
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
