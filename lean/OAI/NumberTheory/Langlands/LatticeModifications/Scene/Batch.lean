module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Sale
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# A batch of tickets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab Filter
open Venue (Crew mix pool mixMap PoolLeg Purse)

variable {ι κ I : Type} {L : Lab ι} {M : Lab κ}

/-- Family of tickets with a common ratio. -/
structure Batch (U : UFrame I) (B : I → Scene L) (n : Seal.Mode)
    (W : I → Venue M) (p : Route ι κ) (g : ∀ i, (B i).seed.Rep (W i).C.Obj) : Prop where
  source : Crew U (fun i => (B i).sec n)
  target : Crew U W
  safe : p.Safe L M
  ready : ∀ᶠ i in U.f, (B i).Ready
  sold : ∃ r, ∀ᶠ i in U.f, (B i).SoldAt n (W i) p (g i) r

namespace Batch

variable {U : UFrame I} {B : I → Scene L} {n : Seal.Mode} {W : I → Venue M}
    {p : Route ι κ} {g : ∀ i, (B i).seed.Rep (W i).C.Obj}
    (b : Batch U B n W p g)
include b

theorem license : ∀ᶠ i in U.f, (W i).License L p :=
  have := b.source.finite
  b.target.staffed.mono fun _ v => v.license b.safe

variable [BookLaw] [SealLaw]

theorem cospan {y} (pay : Purse U W (p L.base) y)
    {z : ∀ i, ((B i).sec n).C.Obj → ℂ}
    (t : ∀ᶠ i in U.f, (B i).Tender n (W i) p (g i) (y i) (z i)) :
    ∃ (D : I → Venue L) (h : ∀ i, (W i).C ⟶ (D i).C)
      (k : ∀ i, ((B i).sec n).C ⟶ (D i).C), ∃ r q,
      PoolLeg U W D p h 1 ∧
      PoolLeg U (fun i => (B i).sec n) D (.id ι) k r ∧
      (∀ᶠ i in U.f, Nonempty (((B i).gen n).post (k i).h ≅ (g i).post (h i).h)) ∧
      Purse U D L.base q ∧
      (∀ᶠ i in U.f, (h i).collect 1 (q i) = y i) ∧
      (∀ᶠ i in U.f, (k i).collect r (q i) = z i) := by
  have := b.source.finite
  have := b.target.finite
  let D := fun i => (W i).defer L p
  have crew : Crew U D :=
    ⟨b.source.ci,b.source.finite,_,b.target.bench.mono fun _ w =>
      (Venue.stock_deferCat w b.safe).inPrint.bench⟩
  obtain ⟨r,s⟩ := b.sold
  let k := fun i => Classical.epsilon ((B i).Ticket n (W i) p (g i) r)
  have hk : ∀ᶠ i in U.f, (B i).Ticket n (W i) p (g i) r (k i) :=
    s.mono fun _ h => Classical.epsilon_spec h
  obtain ⟨c,f⟩ := pay.bound
  refine ⟨D,fun i => (W i).delay L p,k,r,fun i => (W i).late L p (y i),
    ⟨b.target,crew,b.safe,b.license.mono fun _ w => w.leg⟩,
    ⟨b.source,crew,(Route.enters_id L).toSafe,?_⟩,hk.mono fun _ h => h.gen,
    ⟨?_, c, ?_⟩, ?_, ?_⟩
  · filter_upwards [hk,b.source.staffed,crew.staffed] with i h v w
    exact Venue.Leg.of_shows v w h.shows
  · filter_upwards [b.license,pay.through] with i w g using (w.late g).isCharge
  · filter_upwards [b.license,pay.through,f] with i w g d using
      g.late_funds w.stock (L.tube_subset_ctube L.base_mem) d
  · filter_upwards [b.license,pay.through] with i w g using w.collect g
  · filter_upwards [b.license,pay.through,hk,t,b.ready] with i w g h a r using a.via r w g h

theorem purse {y} (pay : Purse U W (p L.base) y)
    {z} (t : ∀ᶠ i in U.f, (B i).Tender n (W i) p (g i) (y i) (z i)) :
    Purse U (fun i => (B i).sec n) L.base z := by
  obtain ⟨_,_,_,_,_,_,k,_,w,_,c⟩ := b.cospan pay t
  exact k.purse w c

end Batch
end OAI.NumberTheory.Langlands.LatticeModifications.Scene
