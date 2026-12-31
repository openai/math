module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dyed
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Partners
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastVenue
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Tender for a case

In a fluent office, a placed case sees each requested fee on a marked
path, getting free quotations almost everywhere. Thus the whole bid
request is live.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι} {o : Office M D} {t : Term I D} {c : Challenge M t}
  {x : TestCase M D}

theorem Office.Fluent.freeAt (k : o.Fluent e.st e.head)
    {a : Entry I D} (v : e.head.Live a) (j) :
    OrdFree e.st a.width (o.duo.cut a.yaw j) :=
  (k.regular.sales _ _ v false).free (k.regular.zone v) j

theorem MarkedFee.cover {y : Sheet M.N D} (m : MarkedFee e.st e.head y)
    (k : o.Fluent e.st e.head) (b : BankZone e.st.U e.region)
    (j) :
    ∀ᶠ i in e.st.U.f, CoverFees ((o.duo.cut y.tag.yaw j) i) (e.region i) (y.box i) :=
  m.marked.elim fun _ g => m.toParcel.coverFees g k.aboard.toAdjusted
    (k.heading.bright m.live).1 k.aboard.toFoundation.wealth b (k.freeAt m.live j)

theorem MarkedFee.tickets {y : Sheet M.N D} (m : MarkedFee e.st e.head y)
    (b : e.Basic) (w : Wealth M) :
    Receipts.Valid e.st.U (padlock e.region y.box) :=
  w.padlock_valid (m.toClear.onBook (b.heading.bright m.live).1.nonneg) b.bank

namespace Challenge.Placed

variable (v : c.Placed e x)
include v

private theorem trialUse :
    x.ctx.Use e.st t.text := by
  have l := v.start.useCtx
  rw [Term.sheet_use] at l
  exact l

theorem dyed (a : e.st.Adjusted) (b : e.Basic)
    (h : c.Valid e) :
    Dyed e.st (x.caster.tag+t.tag).width
      (together x.caster.text t.text) x.stamp.mark :=
  let g := v.ready.inked_term h.start v.trialUse
  g.1.dyed a (b.heading.bright v.start.live).1 g.2

theorem shortage (b : e.Basic) (w : Wealth M)
    (p : c.Preview e.st o (x.caster.sheet M) x.stamp.mark) :
    Tendsto
      (fun i => (c.request o x.caster.tag.yaw).shortage e.region x.caster.text i /
        e.st.unit x.stamp.mark i)
      e.st.U.f (𝓝 0) :=
  p _ _ _ ((v.start.markedFee v.ready).tickets b w)
    (fun j => ((v.port j).markedFee v.ready).tickets b w)
    (fun j => ((v.dest j).markedFee v.ready).tickets b w)

theorem live (b : e.Basic) (h : c.Valid e) (k : o.Fluent e.st e.head) :
    ∀ᶠ i in e.st.U.f,
      (c.request o x.caster.tag.yaw).Live e.region x.caster.text i := by
  have dy := v.dyed k.aboard.toAdjusted b h
  have s := dy.coverFee k.aboard.toAdjusted k.aboard.toFoundation.wealth b.bank
    (k.freeAt v.start.live false)
  have port := eventually_all.mpr fun j =>
    ((v.port j).markedFee v.ready).cover k b.bank false
  have dest := eventually_all.mpr fun j =>
    ((v.dest j).markedFee v.ready).cover k b.bank true
  have aim := eventually_all.mpr fun j => Loom.uses (L := e.loom) (h.aim j)
  have via := eventually_all.mpr fun j => eventually_all.mpr fun k =>
    Loom.uses (L := e.loom) (h.via j k)
  filter_upwards [b.bank, TestCase.caster_apart v.trialUse, s, port, dest, aim, via]
    with i bi f s p d a m
  exact ⟨bi,k.aboard.furnished _,f,s,p,d,fun j => a j _,fun j l => m j l _⟩

end Challenge.Placed

omit [AddCommGroup D] in
theorem Challenge.Quote.Live.same {g : c.Quote}
    {r} {X Y : I → Tokens} {i}
    (h : g.Live r X i) (e : X i = Y i) :
    g.Live r Y i := by
  have d : Batch.text M X i = Batch.text M Y i :=
    congrArg (fun z => Batch.text M (fun _ => z) i) e
  refine ⟨h.bank,h.furnished,?_,?_,?_,?_,h.aim,h.via⟩
  · rw [← e]; exact h.fresh
  · rw [← e]; exact h.high
  · intro j
    change CoverFees _ _ ((Batch.text M Y i).mul _)
    rw [← d]; exact h.port j
  · intro j
    change CoverFees _ _ ((Batch.text M Y i).mul _)
    rw [← d]; exact h.low j

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
