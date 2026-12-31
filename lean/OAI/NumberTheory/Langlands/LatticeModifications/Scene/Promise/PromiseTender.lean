module

public import OAI.NumberTheory.Langlands.LatticeModifications.At
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Promise
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Batch
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.Redemption

/-! # Pullback of tenders at matching samples -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab Filter
open Venue (mix pool mixMap Purse)
open Catalog (family)

variable {ι κ I : Type} {L : Lab ι} {M : Lab κ}
    {A : Scene L} {m n : Seal.Mode} {p : Route ι κ}
    {U : UFrame I} {B : I → Scene L} {W : I → Venue M}
    {g : A.seed.Rep (mix U W).C.Obj} {g' : ∀ i, (B i).seed.Rep (W i).C.Obj}
    {F : (A.sec m).C ⟶ (mix U (fun i => (B i).sec n)).C} {r : ℝ}

theorem Promise.tender [BookLaw] [Price.InitialAPI] [SealLaw]
    (c : A.Promise m U B n W g g' F)
    (a : A.Ready) (b : Batch U B n W p g')
    (f : A.Runs m (mix U (fun i => (B i).sec n)).P.price r F)
    {y} (pay : Purse U W (p L.base) y)
    {z} (t : ∀ᶠ i in U.f, (B i).Tender n (W i) p (g' i) (y i) (z i)) :
    A.Tender m (mix U W) p g (pool U W y) (F.collect r (pool U (fun i => (B i).sec n) z)) := by
  obtain ⟨D,h,k,d,q,H,K,i,w,ph,pk⟩ := b.cospan pay t
  have seat : ∀ ⦃z⦄, z ∈ L.tube → m.Complete ((mix U D).P.price z) :=
    fun _ hz => m.complete (H.target.stock.inPrint.complete hz)
  have y := w.pool H.target (L.tube_subset_ctube L.base_mem)
  have v : (mix U W).License L p := ⟨b.target.mix,b.source.finite,b.safe⟩
  rw [← H.collect w ph, ← K.collect w pk, ← y.isCharge.collect_comp,
    a.tender_exchange v H.target.mix seat H.leg y]
  exact ⟨_,_,⟨c D H.target.stock.inPrint.valid h k H.via K.via i,
    fun _ hz => (f hz).trans (K.leg.shows K.source.mix K.target.mix hz)⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
