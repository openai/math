module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Reward
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Promise.PromiseTender
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.WardSale

/-! # Congruence at flat reward -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab _root_.Filter Collapse
open Venue (Crew mix)
open Till

variable {σ I : Type} {L : Lab σ} {d : Direction L}
    {A : Scene L} {U : UFrame I} {B : I → Scene L} {m n : Seal.Mode}
    {F : (A.sec m).C ⟶ (mix U (fun i => (B i).sec n)).C}
    {P : ∀ i, (B i).Passbook d} {r : ℝ} {dim : ℕ}

open Venue (pool)

theorem Reward.cong [BookLaw] [Price.InitialAPI] [SealLaw]
    (h : A.Reward m U B n P F) (a : A.Ready)
    (b : ∀ᶠ i in U.f, (B i).Ready) (c : Crew U (fun i => (B i).sec n))
    (p : ∀ᶠ i in U.f, (P i).Flush n dim)
    (f : A.Runs m (mix U (fun i => (B i).sec n)).P.price r F)
    {s t} (hs : d.Eligible s) (ht : d.Eligible t) (e : d.desk.Cong s t) :
    F.collect r (pool U (fun i => (B i).sec n) (fun i => (P i).issue n s)) =
      F.collect r (pool U (fun i => (B i).sec n) (fun i => (P i).issue n t)) := by
  obtain ⟨g,q,y⟩ := h
  let T := fun i => (P i).till
  have l : League U T dim := ⟨c.finite,c.ci,p.mono fun _ h => h.valid⟩
  have lift := l.lift d.desk.top
  have batch : Batch U B n (grounds T) d.old (fun i => (P i).seed) :=
    ⟨c,l.crew,l.direction.safe,b,1,p.mono fun _ h => h.one⟩
  have free := l.free lift (p.mono fun _ h => h.scalar)
  have pay {u} (hu : d.Eligible u) :
      A.Tender m (merger U T) d.old g (payroll U T u)
        (F.collect r (pool U (fun i => (B i).sec n) (fun i => (P i).issue n u))) :=
    q.tender a batch f (l.purse hu) (p.mono fun _ h => h.sold.tender _)
  exact ((pay hs).ward free y a l.license (l.through hs) (l.through ht)
    (fun _ => l.ward_eq lift hs ht e)).unique a l.license (l.through ht) (pay ht)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
