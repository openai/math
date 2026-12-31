module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Rebate
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Reward.RewardCong

/-! # Rebate implies congruence -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab _root_.Filter Collapse
open Venue (Crew mix pool)
open Till

variable {σ I : Type} {L : Lab σ} {d : Direction L}
    {A : Scene L} {U : UFrame I} {B : I → Scene L} {m n : Seal.Mode}
    {F : (A.sec m).C ⟶ (mix U (fun i => (B i).sec n)).C}
    {P : ∀ i, (B i).Passbook d} {r : ℝ} {dim : ℕ}

set_option backward.isDefEq.lazyProjDelta false

theorem Rebate.cong [BookLaw] [Price.InitialAPI] [SealLaw]
    (h : A.Rebate m U B n P F) (a : A.Ready)
    (b : ∀ᶠ i in U.f, (B i).Ready) (c : Crew U (fun i => (B i).sec n))
    (p : ∀ᶠ i in U.f, (P i).Flush n dim)
    (f : A.Runs m (mix U (fun i => (B i).sec n)).P.price r F)
    {s t} (hs : d.Eligible s) (ht : d.Eligible t) (e : d.desk.Cong s t) :
    F.collect r (pool U (fun i => (B i).sec n) (fun i => (P i).issue n s)) =
      F.collect r (pool U (fun i => (B i).sec n) (fun i => (P i).issue n t)) := by
  obtain ⟨G,k,dense,w⟩ := h
  have := dense.iso
  let T := fun i => (P i).till
  have l : League U T dim := ⟨c.finite,c.ci,p.mono fun _ h => h.valid⟩
  have batch : Batch U B n (grounds T) d.old (fun i => (P i).seed) :=
    ⟨c,l.crew,l.direction.safe,b,1,p.mono fun _ h => h.one⟩
  let q := fun u => pool U (fun i => (B i).sec n) (fun i => (P i).issue n u)
  have transfer {u} (hu : d.Eligible u) : F.collect r (q u) =
      (inv (A.crop m k)).collect 1 (((A.crop m k) ≫ F).collect (1 * r) (q u)) := by
    have hc : IsCharge (C := (mix U (fun i => (B i).sec n)).C.triCat) (q u) :=
      ((batch.purse (l.purse hu) (p.mono fun _ h => h.sold.tender _)).pool c
        (L.tube_subset_ctube L.base_mem)).isCharge
    rw [← hc.collect_comp, IsIso.inv_hom_id_assoc, one_mul, one_mul]
  rw [transfer hs,transfer ht]
  exact congrArg ((inv (A.crop m k)).collect 1) (w.cong (a.pre k) b c p
    (fun _ hz => ((a.crop m k).2 hz).trans (f hz)) hs ht e)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
