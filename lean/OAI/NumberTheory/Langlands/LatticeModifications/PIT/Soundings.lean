module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FeeKit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FeeSample

/-!
# Signed estimates and ambient operations

We compare claiming on a packet with reading off the original plate on
the corresponding root words. Do this in two steps:

* In marker fog the fee maps are isomorphisms. So on any selected
  term the signed cut is in exact PP correspondence with the plate.
  Estimates on costs of defects, for all ordinary words, thus yield
  estimates on costs of signed defects, uniformly over terms.
* The Mixer fuses (each year) signed cuts to a claim. This carries
  uniform estimates to aggregate estimates.

More generally, a cut on the packet *tracks* a plate if it factors
in this way, via *some* cut for each sampled word+stamp+receipt.
This property is closed under lattice operations and images and
preimages under compatible scalars. We never need to form a
"Fog on terms" (which might require a non-ultrafilter version).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I}

public theorem Dial.seam_scalar {J : Type} [Fintype J] {i : I} {q A X}
    (a : Dial M i q (A : J → Tokens) X)
    {o : Lamp (M.bench i)} (w : o.eye.Power)
    {k : Scalar o.C} (h : o.Compatible k) :
    (a.seam w).Arrow (a.seam w) (fun _ => k.app _) (k.app _) := by
  rw [seam, Lamp.coil_arrow]
  intro j
  erw [← h (M.V i (A j))]
  exact k.natural _

variable [Serre.Available.{0}] {p : Lamps M} {s : Station I}
  {B : Kite.Provider M} {x : Qty} {a : Batch M.N}

namespace Signed

abbrev Hue (p : Lamps M) :=
  ∀ i (z : FeeSample M i), Sb (z.center p)

/-- Environment for one estimate. -/
structure Job (p : Lamps M) (s : Station I) (x : Qty) (a : Batch M.N) where
  B : Kite.Provider M
  anchor : Anchor s p B
  m : Stamping a
  floats : Floats s x m
  r : Receipts M a
  valid : Receipts.Valid s.U r

namespace Job

variable (k : Job p s x a)

abbrev sample (i) (j : (a i).idx) : FeeSample M i := ⟨a.words i j, k.m i j, k.r i j⟩

omit [Serre.Available] in
theorem poll {z} (h : Picks s.U k.sample z) : FeePoll s x z :=
  (k.floats.roll k.anchor.toAdjusted).feePoll k.valid h

abbrev seam (i) (e : a.Aligned i) :=
  (Dial.basic e).seam (powerLine k.anchor.full i)

abbrev Family (p : Lamps M) (a : Batch M.N) := ∀ i, Sb (glow p a i)

structure Painted (P : Plate p) (U : Family p a) (c : Hue p) : Prop where
  unary {z} (h : FeePoll s x z) : (h.overlap k.anchor).Cut
    (fun i => P.cut i (z i).r.root) (fun i => c i (z i))
  aggregate : ∀ᶠ i in s.U.f, ∀ e, (k.seam i e).Cut (fun j => c i (k.sample i j)) (U i)

def Tracks (P : Plate p) (U : Family p a) :=
  ∃ c, k.Painted P U c

theorem claim (P : Plate p) : k.Tracks P (P.claim k.r) :=
  ⟨fun i z => P.signed i z.A z.r,
    fun h => (h.overlap k.anchor).cut_push _,
    .of_forall fun i e =>
      (Dial.basic e).seam_cut _ (k.anchor.full i).bright P (k.r i)⟩

theorem top : k.Tracks ⊤ (fun _ => ⊤) :=
  ⟨fun _ _ => ⊤, fun h => (h.overlap k.anchor).cut_top,
    .of_forall fun i e => (k.seam i e).top_cut⟩

theorem bot : k.Tracks ⊥ (fun _ => ⊥) :=
  ⟨fun _ _ => ⊥, fun h => (h.overlap k.anchor).cut_bot,
    .of_forall fun i e => (k.seam i e).bot_cut⟩

variable {k} {P Q : Plate p} {U V : Family p a} {c d : Hue p}

theorem Tracks.sup (u : k.Tracks P U) (v : k.Tracks Q V) :
    k.Tracks (max P Q) (fun i => U i ⊔ V i) := by
  obtain ⟨c,u⟩ := u; obtain ⟨d,v⟩ := v
  refine ⟨fun i z => c i z ⊔ d i z, fun h => (u.unary h).sup (v.unary h), ?_⟩
  filter_upwards [u.aggregate,v.aggregate] with i ui vi e using (ui e).sup (vi e)

theorem Tracks.inf (u : k.Tracks P U) (v : k.Tracks Q V) :
    k.Tracks (min P Q) (fun i => U i ⊓ V i) := by
  obtain ⟨c,u⟩ := u; obtain ⟨d,v⟩ := v
  refine ⟨fun i z => c i z ⊓ d i z, fun h => (u.unary h).inf (v.unary h), ?_⟩
  filter_upwards [u.aggregate,v.aggregate] with i ui vi e using (ui e).inf (vi e)

variable {α : Scalars p}

theorem overlap_scalar (k : Job p s x a) {z} (h : FeePoll s x z) (α : Scalars p) :
    (h.overlap k.anchor).Arrow (h.overlap k.anchor)
      (fun i => (α i).app _) (fun i => (α i).app _) :=
  (h.overlap k.anchor).arrow _ (.of_forall fun i => ((α i).natural _).symm)

theorem Tracks.push (u : k.Tracks P U) (hα : Compat s α) :
    k.Tracks (P.push α) (fun i => ((α i).app _).push (U i)) := by
  obtain ⟨c,u⟩ := u
  refine ⟨fun i z => ((α i).app _).push (c i z),
    fun h => (k.overlap_scalar h α).push (u.unary h), ?_⟩
  filter_upwards [u.aggregate,hα] with i ui hi e
  exact ((Dial.basic e).seam_scalar _ hi).push (ui e)

theorem Tracks.pull (u : k.Tracks P U) (hα : Compat s α) :
    k.Tracks (P.pull α) (fun i => ((α i).app _).pull (U i)) := by
  obtain ⟨c,u⟩ := u
  refine ⟨fun i z => ((α i).app _).pull (c i z),
    fun h => (k.overlap_scalar h α).pull (u.unary h), ?_⟩
  filter_upwards [u.aggregate,hα] with i ui hi e
  exact ((Dial.basic e).seam_scalar _ hi).pull (ui e)

abbrev probe (s : Station I) (c d : Hue p) (i) (z : FeeSample M i) :=
  z.charge s p ((c i z).defect (d i z))

abbrev bill (U V : Family p a) (i) := (p i).ν ((U i).defect (V i))

theorem Painted.tender (u : k.Painted P U c) (v : k.Painted Q V d) :
    Tender s.U (Stamping.mass s k.m)
      (fun i j => probe s c d i (k.sample i j)) (bill U V) := by
  refine k.floats.loadBound.tender k.anchor.full
    (fun i j => (c i (k.sample i j)).defect (d i (k.sample i j)))
    (fun i => (U i).defect (V i)) ?_
  filter_upwards [k.floats.aligned, u.aggregate, v.aggregate] with i e ui vi
  exact (ui e).defect_iso (vi e)

theorem Painted.subtle (u : k.Painted P U c) (v : k.Painted Q V d)
    (H : ∀ z, FeePoll s x z →
      Tendsto (fun i => probe s c d i (z i)) s.U.f (𝓝 0)) :
    Subtle s p U V :=
  (u.tender v).minute (fun i => (p i).film.nonneg _)
    (Minute.select k.sample (probe s c d) fun z hz => H z (k.poll hz))

namespace Tracks

theorem order (u : k.Tracks P U) (v : k.Tracks Q V) (h : OrdLE s x P Q) :
    Subtle s p U V := by
  obtain ⟨_,u⟩ := u; obtain ⟨_,v⟩ := v
  exact u.subtle v fun _ e =>
    ((u.unary e).defect (v.unary e)).tendsto (h _ _ (e.root k.anchor.toAdjusted))

theorem unique (u : k.Tracks P U) (v : k.Tracks P V) : Both s U V := by
  obtain ⟨_,u⟩ := u; obtain ⟨_,v⟩ := v
  exact ⟨u.subtle v fun _ e => (u.unary e).vanish (v.unary e),
    v.subtle u fun _ e => (v.unary e).vanish (u.unary e)⟩

variable (u : k.Tracks P U) (v : k.Tracks Q V)
include u v

theorem rate {δ m : ℝ}
    (h : ∀ A n, OrdMark s x A n → Tendsto (plateQuote s P Q A n) s.U.f (𝓝 δ))
    (e : Tendsto (Stamping.mass s k.m) s.U.f (𝓝 m)) :
    Tendsto (bill U V) s.U.f (𝓝 (δ*m)) := by
  obtain ⟨c,u⟩ := u; obtain ⟨d,v⟩ := v
  rw [mul_comm]
  refine (u.tender v).tendsto
    (UniformBill.select k.sample (probe s c d) ?_ (fun _ => inferInstance)) e
  intro z hz
  have w := k.poll hz
  exact ((u.unary w).defect (v.unary w)).tendsto (h _ _ (w.root k.anchor.toAdjusted))

theorem bound
    (h : ∀ A n, OrdMark s x A n → ∃ c, ∀ᶠ i in s.U.f, plateQuote s P Q A n i ≤ c) :
    ∃ c, ∀ᶠ i in s.U.f, bill U V i ≤ c := by
  obtain ⟨c,u⟩ := u; obtain ⟨d,v⟩ := v
  refine (u.tender v).limited
    (Limited.select k.sample (probe s c d) ?_ (fun _ => inferInstance))
  intro z hz
  have w := k.poll hz
  exact ((u.unary w).defect (v.unary w)).bounded (h _ _ (w.root k.anchor.toAdjusted))

theorem ceiling {δ} (h : OrdLEUpTo s x P Q δ) :
    ∀ ε > 0, ∀ᶠ i in s.U.f, bill U V i ≤ Stamping.mass s k.m i * δ + ε := by
  obtain ⟨c,u⟩ := u; obtain ⟨d,v⟩ := v
  refine (u.tender v).low
    (Low.select k.sample (probe s c d) ?_ (fun _ => inferInstance))
  intro z hz
  have w := k.poll hz
  exact ((u.unary w).defect (v.unary w)).upper (fun _ hδ =>
    (h _ _ (w.root k.anchor.toAdjusted)).mono (fun _ b => b.trans hδ.le))

end Tracks

theorem reckoning (k : Job p s x a) : Reckoning s p x k.r where
  top := (k.claim _).unique k.top
  bot := (k.claim _).unique k.bot
  max P Q := (k.claim _).unique ((k.claim P).sup (k.claim Q))
  min P Q := (k.claim _).unique ((k.claim P).inf (k.claim Q))
  push P _ h := (k.claim _).unique ((k.claim P).push h)
  pull P _ h := (k.claim _).unique ((k.claim P).pull h)
  order h := (k.claim _).order (k.claim _) h
  bound h := (k.claim _).bound (k.claim _) h
  rate := by
    intro P Q d h c g v t
    let k' : Job p s x a := { k with
      m := g
      floats := { k.floats with
        valid := v
        bound := ⟨c+1, t.eventually (ge_mem_nhds (lt_add_one _))⟩ } }
    exact (k'.claim P).rate (k'.claim Q) h t

end Job
end Signed

public theorem Anchor.soundings (g : Anchor s p B) : Soundings s p where
  fees := g.fees
  reckon := by
    intro x a sw r hr
    obtain ⟨m,h⟩ := sw.floats
    exact Signed.Job.reckoning ⟨B,g,m,h,r,hr⟩
  ceiling := by
    intro a m x r P Q δ h hr he
    let k : Signed.Job p s x a := ⟨B,g,m,h,r,hr⟩
    exact (k.claim P).ceiling (k.claim Q) he

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
