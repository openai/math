module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Encore
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Dense.Lift
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Lifts
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! # Encore from recovery with paid scenes ready -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle

open _root_.CategoryTheory DG Lab _root_.Filter Wall
open Venue (mix mixMap PoolLeg)

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} {b : Bundle U Q}
    {f : (A.sec m).C ⟶ b.mixFlat.C} {d : ℕ}
    {G : Graph} {k : G.Map A.seed} {s : ∀ i, G.Dap (b.B i).seed}

variable [SealLaw]
    {H : I → Graph} {j : ∀ i, (b.B i).seed.Map (H i)}
    {y : ∀ i, (H i).Rep (b.paid i).C.Obj}

private theorem lights (e : b.Intact f d) (w : ∀ᶠ i in U.f, (b.paidScene y i).Ready) (n) :
    PoolLeg U (b.tickets y n) b.paid (.id _) (b.spots y n) 1 := by
  have l : Till.League U b.T d :=
    ⟨inferInstance,e.crew.ci,e.flush.mono fun _ h => h.valid⟩
  have a : Venue.Crew U (b.tickets y n) := by
    refine ⟨e.crew.ci,inferInstance,d,?_⟩
    filter_upwards [l.valid,w] with i v r
    exact v.bench.pull (fun h => r.display n h) (fun _ => rfl)
  refine ⟨a,l.crew,.of_closed (fun _ h => h),?_⟩
  filter_upwards [w,a.staffed,l.crew.staffed] with i r v t
  exact .of_shows v t (r.see n).shows

variable [BookLaw] [Price.InitialAPI]

theorem Recovered.encore (e : b.Recovered f d k s)
    (w : ∀ᶠ i in U.f, (b.paidScene y i).Ready)
    (castSeed : ∀ᶠ i in U.f, (b.P i).seed = (y i).pre (j i)) (g : A.Dense m k) :
    b.Encore j y f d k s := by
  have p := lights e.toIntact w
  refine ⟨e,w,p,?_⟩
  intro l v t n
  obtain ⟨q,d,c,r⟩ := g.lift_samples e.full e.total (p n)
    (y := fun i => ((b.paidScene y i).gen n).pre (j i))
    (t.row e.total (p n).target.stock.inPrint.valid
      (by
        filter_upwards [w,castSeed] with i u eq
        rw [eq]
        exact ⟨Graph.Rep.isoPre (u.comp_see n).some.symm (j i)⟩))
    (fun _ => interior_lift e.healthy) v.runs
  exact ⟨q,d,c,r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle
