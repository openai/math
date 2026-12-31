module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Law
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Collect
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! # Canonical ticket comparison -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle

open _root_.CategoryTheory DG Lab _root_.Filter Wall
open Venue (mix mixMap PoolLeg)

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} (b : Bundle U Q)

variable [BookLaw] {b}
    {f : (A.sec m).C ⟶ b.mixFlat.C} {d : ℕ}

lemma Intact.square (a : b.Intact f d) :
    ∃ s : b.Square, s.r = 1 ∧ s.s = 1 := by
  let L := orthant σ
  let e := Q.dir.old
  let D := fun i => (b.paid i).defer L e
  have crew : Venue.Crew U D :=
    ⟨a.crew.ci, inferInstance, _, a.batch.target.bench.mono fun _ w =>
      (Venue.stock_deferCat w a.batch.safe).inPrint.bench⟩
  let k := fun i => Classical.epsilon ((b.B i).Ticket b.n (b.paid i) e (b.P i).seed 1)
  have hk : ∀ᶠ i in U.f, (b.B i).Ticket b.n (b.paid i) e (b.P i).seed 1 (k i) :=
    a.flush.mono fun _ h => Classical.epsilon_spec h.one
  refine ⟨⟨D, fun i => (b.paid i).delay L e,k,1,1,
    ⟨a.batch.target,crew,a.batch.safe,a.batch.license.mono fun _ w => w.leg⟩,
    ⟨a.crew,crew,(Route.enters_id L).toSafe,?_⟩, hk.mono fun _ h => h.gen⟩, rfl,rfl⟩
  filter_upwards [hk,a.crew.staffed,crew.staffed] with i h v w
  exact Venue.Leg.of_shows v w h.shows

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle
