module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Batch

/-! # Revival collects horizontal ticket payments -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle

open _root_.CategoryTheory DG Lab _root_.Filter Wall
open Venue (mix mixMap PoolLeg)

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} (b : Bundle U Q)

variable {b}
    {f : (A.sec m).C ⟶ b.mixFlat.C} {l : (A.sec m).C ⟶ b.merger.C}
    {d : ℕ}

namespace Intact

theorem league (h : b.Intact f d) :
    Till.League U b.T d :=
  ⟨inferInstance, h.crew.ci, h.flush.mono fun _ a => a.valid⟩

theorem batch (h : b.Intact f d) :
    Scene.Batch U b.B b.n b.paid Q.dir.old (fun i => (b.P i).seed) :=
  ⟨h.crew, h.league.crew, h.league.direction.safe,
    h.ready, 1, h.flush.mono fun _ a => a.one⟩

end Intact

variable [BookLaw] [Price.InitialAPI]

open Venue (Purse pool)

private theorem compare (a : b.Intact f d) (rev : b.Revival f l) (s : b.Square)
    {y z q} (pay : Purse U s.D (orthant σ).base q)
    (py : ∀ᶠ i in U.f, (s.h i).collect s.r (q i) = y i)
    (pz : ∀ᶠ i in U.f, (s.k i).collect s.s (q i) = z i) :
    l.collect 1 (pool U b.paid y) = f.collect 1 (pool U b.flat z) := by
  have hc := (pay.pool s.flat.target ((orthant σ).tube_subset_ctube
    (orthant σ).base_mem)).isCharge
  rw [← s.paid.collect pay py, ← s.flat.collect pay pz,
    ← hc.collect_comp, ← hc.collect_comp, one_mul, one_mul]
  change _ = (f ≫ s.K).collect _ _
  have t := (orthant σ).base_mem
  have paid := rev.paid s t
  rw [← rev.comm s] at paid
  change (l ≫ s.H).collect _ _ = _
  rw [← rev.comm s]
  have e := (a.shows t).trans
    (s.flat.leg.shows s.flat.source.mix s.flat.target.mix t)
  rw [one_mul] at e
  exact paid.collect_eq e hc

variable [SealLaw]

theorem Revival.collect (rev : b.Revival f l) (a : b.Intact f d)
    {y} (pay : Purse U b.paid (Q.dir.old (orthant σ).base) y)
    {z} (t : ∀ᶠ i in U.f, (b.B i).Tender b.n (b.paid i) Q.dir.old (b.P i).seed (y i) (z i)) :
    l.pull (pool U b.paid y) = f.pull (pool U b.flat z) := by
  obtain ⟨D,h,k,s,q,H,K,i,w,ph,pk⟩ := a.batch.cospan pay t
  rw [← DMap.collect_one, ← DMap.collect_one]
  exact compare a rev ⟨D,h,k,1,s,H,K,i⟩ w ph pk

/-- Collection identity for the reading at zero. -/
theorem Revival.payroll (rev : b.Revival f l) (a : b.Intact f d)
    {s} (h : Q.dir.Eligible s) :
    l.pull (Till.payroll U b.T s) = f.pull (pool U b.flat (fun i => (b.P i).issue b.n s)) :=
  rev.collect a (a.league.purse h)
    (a.flush.mono fun _ t => t.sold.tender _)

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle
