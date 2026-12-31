module

public import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Freshwater
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Worn
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Load
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBound
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FeeSample
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RunOne
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BareFluent

/-!
# Shoal with varied term widths

Coordinates need not have one annual width. What matters for the bare
tests is that picking any term retrieves a signed site eligible at the
limiting width. This supplies the roll and seam estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Littoral

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Payroll
open scoped Topology

/-- Common-marker coast predicate. -/
structure Coast (s : Station I) (m : I → Marker) (p : Sheet M.N Idle) : Prop where
  aligned : ∀ᶠ i in s.U.f, p.box.Aligned i
  white : s.F.White p.tag.width
  book : OnBook s.U p.box
  mass : ∃ c, ∀ᶠ i in s.U.f, weight M p.box i * s.unit m i ≤ c
  wears (A) : Picks s.U p.box.words A → Worn s p.tag.width m A

variable {s : Station I} {m : I → Marker} {p : Sheet M.N Idle}
variable {v : Viewer M}

abbrev stripe (a : Batch M.N) (m : I → Marker) : Stamping a :=
  fun i _ => m i

theorem stripe_mass (a : Batch M.N) :
    Stamping.mass s (stripe a m) = fun i => weight M a i * s.unit m i := by
  funext i
  rw [weight,Finset.sum_mul]
  rfl

namespace Coast

variable (h : Coast s m p) (d : Bare.Dock s v.lamp)

include h

theorem site (A) (e : Picks s.U p.box.words A) :
    Mark s p.tag.width A m :=
  (h.wears A e).mark h.white

theorem load :
    LoadBound s (stripe p.box m) p.box.termAux := by
  change ∃ c, ∀ᶠ i in s.U.f, Stamping.mass s (stripe p.box m) i ≤ c
  rw [stripe_mass]
  exact h.mass

include d

theorem forms : Receipts.Valid s.U (Office.forms M p.box) :=
  d.aboard.toFoundation.wealth.forms h.book

theorem limited :
    Limited s.U (charges s v.lamp (stripe p.box m) (p.box.centers v.lamp)) := by
  obtain ⟨c,k⟩ := d.aboard.cost_bound p.tag.width
  refine Limited.select p.box.words
    (fun i A => (v.lamp i).ν ((v.lamp i).eval (M.V i A)) / s.unit m i)
    ?_ (fun _ => inferInstance)
  exact fun A e => ⟨c,k A m (h.site A e)⟩

theorem tender :
    Tender s.U (Stamping.mass s (stripe p.box m))
      (charges s v.lamp (stripe p.box m) (p.box.centers v.lamp))
      (fun i => (v.lamp i).ν (v.obj p.box i)) := by
  apply h.load.tender d.aboard.full
  filter_upwards [h.aligned] with i e
  exact ⟨((Dial.basic e).seam (powerLine d.aboard.full i)).iso⟩

theorem seen : Seen s v p := by
  obtain ⟨c,b⟩ := (h.tender d).limited (h.limited d)
  exact ⟨c,b.mono fun i x => le_trans (dock_cost d i _).symm.le x⟩

theorem dust [Serre.Available.{0}]
    (zero : HasMass s m p.box 0) :
    IsZeroA ((v.reader s.U).obj p) := by
  have y : IsZeroA (v.airObj s p.box) :=
    (thin_iff_air s v.lamp _).mp ((h.tender d).dust
      (fun i => (v.lamp i).film.nonneg _) (h.limited d) (by rwa [stripe_mass]))
  exact (d.clearGlass.path.beam_faithful s.U).of_map_isZero
    (y.of_iso (d.clearGlass.iso s _ ((h.seen d).bounded d)).symm)

variable [Serre.Available.{0}]

omit h in
theorem overlap {A x} (a : Mark s x A m) (sp : RoleSpare s.U A)
    {f : ∀ i, Slip M i} (e : Auth s A f) :
    (stampGauge s v.lamp m).Overlap (fun i => (v.lamp i).eye.map ((f i).map (A i))) := by
  have z := e.credit a.allowed sp
  have k := d.aboard.toFoundation.vacant z.allowed z.approaches z.mint
  obtain ⟨b,c⟩ := k.mark (e.root d.aboard.toAdjusted a sp).1.toMark (e.fits a) e.join
  exact .mk b c

theorem top {r : Receipts M p.box} (g : Receipts.Valid s.U r) :
    Subtle s v.lamp (fun _ => ⊤) ((⊤ : Plate v.lamp).claim r) := by
  let P : Plate v.lamp := ⊤
  let Z (i) (u : Tokens × Slip M i) := Sb.defect ⊤ (P.signed i u.1 u.2)
  refine h.load.thin d.aboard.full
    (fun i j => Z i (p.box.words i j,r i j)) _ ?_ ?_
  · filter_upwards [h.aligned] with i e
    exact ((Dial.basic e).seam (powerLine d.aboard.full i)).top_cut.defect_iso
      ((Dial.basic e).seam_cut _ (d.aboard.full i).bright P (r i))
  · let : ∀ i, Nonempty (Tokens × Slip M i) := fun _ => ⟨(∅,⟨∅,∅,0⟩)⟩
    refine Minute.select (fun i j => (p.box.words i j,r i j))
      (fun i u => (v.lamp i).ν (Z i u) / s.unit m i) ?_
    intro z e
    have w := h.wears (fun i => (z i).1)
      (e.mono fun _ ⟨j,t⟩ => ⟨j,congrArg Prod.fst t⟩)
    have b : Auth s (fun i => (z i).1) (fun i => (z i).2) := by
      filter_upwards [e,g] with i ⟨j,t⟩ k
      rw [← t]; exact k j
    have k := overlap d (w.mark h.white) w.ok.spare b
    exact k.cut_top.vanish (k.cut_push (fun _ => ⊤))

omit [Serre.Available.{0}] in
theorem bot (r : Receipts M p.box) :
    Subtle s v.lamp ((⊥ : Plate v.lamp).claim r) (fun _ => ⊥) := by
  suffices ∀ᶠ i in s.U.f, (⊥ : Plate v.lamp).claim r i = ⊥ from by
    apply tendsto_const_nhds.congr'
    filter_upwards [this] with i e
    exact (Lamp.gap_low _ e.le).symm
  filter_upwards [h.aligned] with i e
  exact ((Dial.basic e).seam_cut (powerLine d.aboard.full i)
    (d.aboard.full i).bright ⊥ (r i)).eq_of_eq
    ((Dial.basic e).seam _).bot_cut (fun _ => Mor.push_bot _)

theorem full : (bareOffice s.F v).FullWindow s p where
  hi := by
    apply top_unique
    have k := (subtle_iff_air ..).mp (h.top d (h.forms d))
    rw [Fuse.cut_top] at k
    exact k
  lo := by
    apply bot_unique
    have k := (subtle_iff_air ..).mp (h.bot d (Office.forms M p.box))
    rw [Fuse.cut_bot] at k
    unfold Office.airRoom
    change Plate.airClaim s ((bareOffice s.F v).duo.lo _) (Office.forms M p.box) ≤ _
    rw [d.lo]
    exact k

end Coast

end OAI.NumberTheory.Langlands.LatticeModifications.Littoral
