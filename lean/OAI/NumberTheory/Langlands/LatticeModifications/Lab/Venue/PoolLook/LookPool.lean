module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Purse
import OAI.NumberTheory.Langlands.BUP.Via
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# A family of legs to a pooled leg

We need only constant scale, source route identity and entrance on target.
Adapting `../PoolMap` which handles the opposite orientation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open CategoryTheory DG _root_.Filter Topology
open Catalog (family)

variable {I ι κ : Type} {L : Lab ι} {M : Lab κ}
    (U : UFrame I) (V : I → Venue L) (W : I → Venue M)

structure PoolLook (p : Route ι κ) (f : ∀ i, (V i).C ⟶ (W i).C) (r : ℝ) : Prop where
  source : Crew U V
  target : Crew U W
  enter : p.Enters L M
  eventually : ∀ᶠ i in U.f, (V i).Leg (W i) L (.id ι) p (f i) r

namespace PoolLook

variable {U V W} {p : Route ι κ} {f : ∀ i, (V i).C ⟶ (W i).C} {r : ℝ}
    (h : PoolLook U V W p f r)
include h

theorem pos : 0 < r :=
  let ⟨_,a⟩ := h.eventually.exists
  a.pos

theorem base : p L.base ∈ M.tube :=
  h.enter.maps L.base_mem

private theorem sent {z} (hz : z ∈ L.ctube) :
    (family U V).Send (family U W) id f z (p z) r :=
  .of_quotes (t := fun _ => r) tendsto_id h.pos tendsto_const_nhds
    (Eventually.of_forall fun _ => mul_comm 1 r) (h.eventually.mono fun _ g => g hz)

variable [BookLaw] [Price.InitialAPI]

theorem via :
    (family U V).bup.Via (family U W).bup id f (mixMap U V W f) := by
  apply (h.sent (L.tube_subset_ctube L.base_mem)).via h.source.stock.inPrint
    h.target.stock.inPrint (L.tube_subset_ctube L.base_mem) h.base
  refine Catalog.SendBand.of_sends (c := 4*h.source.degree + 4*h.target.degree) tendsto_id ?_
  filter_upwards [h.eventually,h.source.bench,h.target.bench] with i g v w
  exact g.base.coarse v w (L.tube_subset_ctube L.base_mem) h.base L.base_mem M.base_mem

theorem leg : (mix U V).Leg (mix U W) L (.id ι) p (mixMap U V W f) r :=
  fun _ hz => (h.sent hz).quotes h.source.stock.inPrint h.target.stock.inPrint
    hz (h.enter.maps_closed hz) h.via

variable {x : ∀ i, (V i).C.Obj → ℂ} {y : ∀ i, (W i).C.Obj → ℂ}
    {z : ι → ℂ} (hz : z ∈ L.ctube) (w : Purse U W (p z) y)
    (c : ∀ᶠ i in U.f, (f i).collect r (y i) = x i)
include hz w c

omit [BookLaw] [Price.InitialAPI] in
theorem purse : Purse U V z x := by
  obtain ⟨k,b⟩ := w.bound
  refine ⟨?_, k, ?_⟩
  · filter_upwards [c,w.eventually] with i e g
    rw [← e]
    exact g.collect _ _
  · filter_upwards [c,b,h.eventually] with i e t g
    rw [← e]
    exact t.collect_quotes (g hz)

theorem collect : (mixMap U V W f).collect r (pool U W y) = pool U V x :=
  h.via.collect h.source.stock.inPrint.valid h.target.stock.inPrint.valid
    (((h.purse hz w c).base h.source hz).cash.summable h.source.stock.inPrint)
    ((w.base h.target (h.enter.maps_closed hz)).cash.summable h.target.stock.inPrint)
    tendsto_id h.pos.ne' tendsto_const_nhds
    (c.mono fun i e => ((f i).collect_eq_iff _ _ h.pos.ne').mp e)

end PoolLook
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
