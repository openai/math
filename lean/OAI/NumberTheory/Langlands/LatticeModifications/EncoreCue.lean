module

public import OAI.NumberTheory.Langlands.LatticeModifications.Repeat
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Collect
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Cues for reading recovery

We give explicit invocations for points of the Reader.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle

open _root_.CategoryTheory DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.Filter Wall
open Lab.Venue (mix mixMap PoolLeg)

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} (b : Bundle U Q)

abbrev deferred (i) := (b.paid i).defer (orthant σ) Q.dir.old

abbrev delayed (i) := (b.paid i).delay (orthant σ) Q.dir.old

def Tickets (k : ∀ i, (b.flat i).C ⟶ (b.deferred i).C) (r : ℝ) :=
  ∀ᶠ i in U.f, (b.B i).Ticket b.n (b.paid i) Q.dir.old (b.P i).seed r (k i)

variable {b} {f : (A.sec m).C ⟶ b.mixFlat.C} {d : ℕ}

theorem Intact.tickets (a : b.Intact f d) : ∃ k, b.Tickets k 1 :=
  ⟨fun _ => Classical.epsilon _, a.flush.mono fun _ h => Classical.epsilon_spec h.one⟩

/-- Specialize revival to the square built in the proof of
`Intact.square`, here using any common-ratio family of tickets. -/
theorem Intact.ticket_comparison [BookLaw] (a : b.Intact f d)
    {k r} (hk : b.Tickets k r) :
    PoolLeg U b.paid b.deferred Q.dir.old b.delayed 1 ∧
    PoolLeg U b.flat b.deferred (.id σ) k r ∧
    ∀ ⦃l⦄, b.Revival f l →
      f ≫ mixMap U b.flat b.deferred k = l ≫ mixMap U b.paid b.deferred b.delayed := by
  have m : Venue.Crew U b.deferred :=
    ⟨a.crew.ci, inferInstance, _, a.batch.target.bench.mono fun _ w =>
      (Venue.stock_deferCat w a.batch.safe).inPrint.bench⟩
  let s : b.Square :=
    ⟨b.deferred,b.delayed,k,1,r,
      ⟨a.batch.target,m,a.batch.safe,a.batch.license.mono fun _ w => w.leg⟩,
      ⟨a.crew,m,(Route.enters_id _).toSafe,by
        filter_upwards [hk,a.crew.staffed,m.staffed] with i h v w
        exact Venue.Leg.of_shows v w h.shows⟩,
      hk.mono fun _ h => h.gen⟩
  exact ⟨s.paid,s.flat,fun _ v => v.comm s⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {border : Legend.Patch l}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D} {b : Album x U} {a : b.Snap}
    [Serre.Available.{0}]
    {p₀ : a.Photo} {r : Spool x U V}

/-- Read both the bare and revival issuing on the fixed quiver. -/
theorem printBoth {z P' c} (e : r.Recovered p₀ z P' c) :
    let b := r.board p₀ z P' c
    let q := ((r.hall p₀.g a).gen c).pre (r.draw p₀.g a)
    let f := r.scan p₀.g a c
    (Catalog.family V b.flat).bup.Issues (G := seeds p₀.g a)
      (fun j => (b.B j).gen b.n) (q.post f.h) ∧
    ∃ l, b.Revival f l ∧
      (Catalog.family V b.paid).bup.Issues (G := seeds p₀.g a)
        (fun j => (b.P j).seed) (q.post l.h) := by
  intro b q f
  obtain ⟨l,v,s⟩ := e.revive
  exact ⟨r.printLoop _ _ c _ e.bare, l, v, r.printLoop _ _ c _ s⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
