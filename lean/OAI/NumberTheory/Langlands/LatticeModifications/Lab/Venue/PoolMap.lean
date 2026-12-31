module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Purse
import OAI.NumberTheory.Langlands.BUP.Via
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# A family of legs to a pooled leg

We need only constant scale, target route identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open CategoryTheory DG _root_.Filter Topology
open Catalog (family)

variable {I ι κ : Type} {L : Lab ι} {M : Lab κ}
    (U : UFrame I) (V : I → Venue M) (W : I → Venue L)

abbrev mixMap (f : ∀ i, (V i).C ⟶ (W i).C) :
    (mix U V).C ⟶ (mix U W).C :=
  (family U V).bup.send (family U W).bup id f

structure PoolLeg (p : Route ι κ) (f : ∀ i, (V i).C ⟶ (W i).C) (r : ℝ) : Prop where
  source : Crew U V
  target : Crew U W
  safe : p.Safe L M
  eventually : ∀ᶠ i in U.f, (V i).Leg (W i) L p (.id ι) (f i) r

namespace PoolLeg

variable {U V W} {p : Route ι κ} {f : ∀ i, (V i).C ⟶ (W i).C} {r : ℝ}
    (h : PoolLeg U V W p f r)
include h

theorem pos : 0 < r :=
  let ⟨_,a⟩ := h.eventually.exists
  a.pos

theorem base : p L.base ∈ M.ctube :=
  h.safe.maps_closed (L.tube_subset_ctube L.base_mem)

private theorem sent {z} (hz : z ∈ L.ctube) :
    (family U V).Send (family U W) id f (p z) z r :=
  .of_quotes (t := fun _ => r) tendsto_id h.pos tendsto_const_nhds
    (Eventually.of_forall fun _ => mul_comm 1 r) (h.eventually.mono fun _ g => g hz)

variable [BookLaw] [Price.InitialAPI]

theorem via :
    (family U V).bup.Via (family U W).bup id f (mixMap U V W f) := by
  apply (h.sent (L.tube_subset_ctube L.base_mem)).via h.source.stock.inPrint
    h.target.stock.inPrint h.base L.base_mem
  refine Catalog.SendBand.of_sends (c := 4*h.source.degree + 4*h.target.degree) tendsto_id ?_
  filter_upwards [h.eventually,h.source.bench,h.target.bench] with i g v w
  exact g.base.coarse v w h.base L.base_mem M.base_mem L.base_mem

theorem leg : (mix U V).Leg (mix U W) L p (.id ι) (mixMap U V W f) r :=
  fun _ hz => (h.sent hz).quotes h.source.stock.inPrint h.target.stock.inPrint
    (h.safe.maps_closed hz) hz h.via

variable {x : ∀ i, (V i).C.Obj → ℂ} {y : ∀ i, (W i).C.Obj → ℂ}
    (w : Purse U W L.base y)
    (c : ∀ᶠ i in U.f, (f i).collect r (y i) = x i)
include w c

omit [BookLaw] [Price.InitialAPI] in
theorem purse : Purse U V (p L.base) x := by
  obtain ⟨k,b⟩ := w.bound
  refine ⟨?_, k, ?_⟩
  · filter_upwards [c,w.eventually] with i e g
    rw [← e]
    exact g.collect _ _
  · filter_upwards [c,b,h.eventually] with i e t g
    rw [← e]
    exact t.collect_quotes g.base

theorem collect : (mixMap U V W f).collect r (pool U W y) = pool U V x :=
  h.via.collect h.source.stock.inPrint.valid h.target.stock.inPrint.valid
    (((h.purse w c).base h.source h.base).cash.summable h.source.stock.inPrint)
    (w.cash.summable h.target.stock.inPrint)
    tendsto_id h.pos.ne' tendsto_const_nhds
    (c.mono fun i e => ((f i).collect_eq_iff _ _ h.pos.ne').mp e)

end PoolLeg
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
