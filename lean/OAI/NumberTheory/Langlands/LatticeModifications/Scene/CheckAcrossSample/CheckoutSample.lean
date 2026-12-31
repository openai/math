module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.CheckAcrossSample.CashierSample
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Checkout
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Batch
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Checking compensation against samples
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab Filter
open Venue (mix pool mixMap Purse)

variable {ι κ ν I : Type} {L : Lab ι} {M : Lab κ} {N : Lab ν}
    {A : Scene L} {m n : Seal.Mode} {V : Venue M} {p : Route ι κ} {g : A.seed.Rep V.C.Obj}
    {U : UFrame I} {B : I → Scene L} {W : I → Venue N}
    {e : Route ι ν} {g' : ∀ i, (B i).seed.Rep (W i).C.Obj}
    {F : (A.sec m).C ⟶ (mix U (fun i => (B i).sec n)).C}
    {G : V.C ⟶ (mix U W).C} {r s : ℝ}

theorem CheckAcrossSample.collect [BookLaw] [Price.InitialAPI] [SealLaw]
    (c : A.CheckAcrossSample m g U B n W g' F G)
    (a : A.Ready) (v : V.License L p)
    (b : Batch U B n W e g')
    (f : A.Runs m (mix U (fun i => (B i).sec n)).P.price r F)
    (u : V.Leg (mix U W) L p e G s)
    {y} (pay : Purse U W (e L.base) y)
    {x} (t : A.Tender m V p g (G.collect s (pool U W y)) x)
    {z} (t' : ∀ᶠ i in U.f, (B i).Tender n (W i) e (g' i) (y i) (z i)) :
    F.collect r (pool U (fun i => (B i).sec n) z) = x := by
  obtain ⟨D,h,k,d,q,H,K,i,w,ph,pk⟩ := b.cospan pay t'
  have seat : ∀ ⦃z⦄, z ∈ L.tube → m.Complete ((mix U D).P.price z) :=
    fun _ hz => m.complete (H.target.stock.inPrint.complete hz)
  have y := w.pool H.target (L.tube_subset_ctube L.base_mem)
  rw [← H.collect w ph, ← y.isCharge.collect_comp,
    a.tender_exchange v H.target.mix seat (u.comp H.leg) y] at t
  rw [← K.collect w pk, ← y.isCharge.collect_comp]
  refine (c D H.target.stock.inPrint.valid h k H.via K.via i).collect seat ?_ y.isCharge t
  exact fun _ hz => (f hz).trans (K.leg.shows K.source.mix K.target.mix hz)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
