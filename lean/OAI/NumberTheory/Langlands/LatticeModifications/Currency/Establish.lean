module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Foundation.TransplantAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.EchoDuel
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Dawn
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Seeing
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Level
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Rich.PacketBound
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.IntegralDegree

/-!
# Establishing the Transplant criteria

For the length control needed for detection, first work at a tube price.
Factor atom evaluation as the exact functor to metal followed by taking
zeroth cohomology. The former is a composition of the functor into the
tester world and a single packet evaluation, each of bounded cost. For the
latter, length is bounded above by mass in the metal price.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

section Batch

open Pair
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

section Pullback

variable {x y u : Hall S} {M : Type}

/-- Kernel comparison under mapping each atom of a slot to a corresponding atom.
The same comparison holds on batches of atoms by using the direct sum of the maps.
We swap at the same time, for convenience. -/
theorem swap_batch_pull (d : Deal y x M) (c : Deal y u M)
    (h : ∀ k, ∃ (i : x.ix) (f : Mor (u.wire k) (x.wire i)),
      ∀ j m, (y.wire j ◁ₐ f).pull (d.ker j i m) = c.ker j k m) :
    ∀ k, ∃ (i : x.batch.ix) (f : Mor (u.batch.wire k) (x.batch.wire i)),
      ∀ j m, (f ▷ₐ y.batch.wire j).pull (d.swap.batch.ker i j m) = c.batch.swap.ker k j m := by
  rw [c.swap_batch]
  choose i f h using h
  have base (k j m) :
      (f k ▷ₐ y.wire j).pull (d.swap.ker (i k) j m) = c.swap.ker k j m := by
    simp only [Deal.swap]
    rw [← Mor.seq_pull, tBraid_nat, Mor.seq_pull, h]
  have r (k j m) :
      (f k ▷ₐ y.batch.wire j).pull (d.swap.batchR.ker (i k) j m) = c.swap.batchR.ker k j m := by
    cases j with
    | unit j => exact base k j m
    | sum g =>
      let Y := fun a => y.wire (g a)
      change (f k ▷ₐ bipro Y).pull (meet fun a =>
          (x.wire (i k) ◁ₐ bipro.proj Y a).pull (d.swap.ker (i k) (g a) m)) =
        meet fun a => (u.wire k ◁ₐ bipro.proj Y a).pull (c.swap.ker k (g a) m)
      simp_rw [pull_meet, ← base, ← Mor.seq_pull, wr_seq_wl, Y, wl_seq_wr]
  intro k
  cases k with
  | unit k => exact ⟨Batch.unit (i k), f k, r k⟩
  | sum g =>
    refine ⟨Batch.sum (i ∘ g), bipro.map (fun a => f (g a)), fun j m => ?_⟩
    change (bipro.map (fun a => f (g a)) ▷ₐ y.batch.wire j).pull (meet fun a =>
        (bipro.proj (fun b => x.wire (i (g b))) a ▷ₐ y.batch.wire j).pull
          (d.swap.batchR.ker (i (g a)) j m)) =
      meet fun a => (bipro.proj (fun b => u.wire (g b)) a ▷ₐ y.batch.wire j).pull
        (c.swap.batchR.ker (g a) j m)
    simp_rw [pull_meet, ← r, ← Mor.seq_pull, ← wr_seq, bipro.map_proj]

end Pullback

theorem controlled_batch {x : Hall.{0} S} {P : Price x.cat}
    (cohom : ∀ i, (x.view i).Cohom)
    (bound : ∀ i, ∃ C : ℝ, ∀ a, len x.coeff (x.view i (x.cat.pack a)) ≤ C * P.mass a) :
    Controlled x.batch P where
  cohom k := by
    cases k with
    | unit i => exact cohom i
    | sum h =>
      intro a b c f g tri
      change ExactA (bipro.map fun i => (x.view (h i)).map (x.cat.packMor f))
        (bipro.map fun i => (x.view (h i)).map (x.cat.packMor g))
      exact (bipro.exact_map_iff ..).mpr fun _ => cohom _ tri
  bound k := by
    cases k with
    | unit i => exact bound i
    | @sum I _ h =>
      let := Fintype.ofFinite I
      choose C hC using bound
      refine ⟨∑ i, C (h i), fun a => ?_⟩
      change len x.coeff (bipro fun i => x.view (h i) (x.cat.pack a)) ≤ _
      rw [Length.apply_bipro, Finset.sum_mul]
      exact Finset.sum_le_sum fun _ _ => hC _ _

end Batch

open DG Permafrost Emission Supply Exchange Pair Pair.Illum

section Length

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {m : f.records I} {O : Objective (f.years I) U F m}
  {g : Focus O} {d : ℕ}

lemma gamma_cohom (p : O.Token) : (g.Γ p).Cohom :=
  fun _ _ _ _ _ h => g.ready.tails.zeroth.exact (g.exact p h)

variable [CanvasLaw] [Test.OperatorLaw]

lemma picture_bounded (v : Clear g d) (p : O.Token) {z} (hz : z ∈ O.L.tube) :
    (O.venue.P.price z).MapBounded g.price.val (g.picture p) := by
  have y : g.gauge.ink.Good 1 :=
    g.ready.tails.toGood.withView v.sharp.scale
  have h := DMap.shows_one.mp ((v.valid.look O.c y).shows hz)
  exact h.mapBounded.trans
    (v.valid.rich.atPacket_bounded _ g.price.property (v.valid.inside hz) p)

lemma gamma_bound (v : Clear g d) {P} (h : BoundedBelow O P) (p : O.Token) :
    ∃ C : ℝ, ∀ a, len (f.E U) (g.Γ p (O.C.pack a)) ≤ C * P.mass a := by
  obtain ⟨z, hz, C, hC⟩ := h
  obtain ⟨K, pos, hK⟩ := (picture_bounded v p hz).mass_pos
  refine ⟨K * C, fun a => ?_⟩
  rw [mul_assoc]
  exact (g.ready.tails.zeroth.length_le_mass ((g.picture p).obj a)).trans
    ((hK a).trans (mul_le_mul_of_nonneg_left (hC a) pos.le))

variable [DayLaw] [CastLaw]

lemma bare_controlled {c : Seal.Mode} {e : Spool f U} {wide}
    (x : Borealis.Bare e F m c wide)
    {b s t} (age : (f.years I).Age U b s t F m) {P} (h : BoundedBelow x.O P) :
    Controlled x.hall.batch P := by
  have v : Clear x.focus (F.light s) := ⟨(dayCabin age).prod.valid, x.finder.sharp⟩
  exact controlled_batch (fun i => gamma_cohom i.p) (fun i => gamma_bound v h i.p)

end Length

section Stage

open scoped Ac

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}

noncomputable abbrev presented {C : TriCat.{0}} {I : Type} (x : Pair.Stage d r C I)
    (p : Pair.Stage.Peels d r) : Venue d r where
  cat := C
  peel := p
  ix := I
  stage := x

-- Abstract over stages at the point of changing presentations (cheaper defeq check).
lemma batch_issue
    {C D G : TriCat.{0}} {I J K : Type}
    (x : Pair.Stage d r C I) (y : Pair.Stage d r D J) (u : Pair.Stage d r G K)
    (p : Pair.Stage.Peels d r)
    {M : Type} [GeneralizedBooleanAlgebra M]
    {a : Deal (y.hall p) (x.hall p) M} {b : Deal (y.hall p) (u.hall p) M}
    {bank : Pair.Bank S} {P : Price C} {Q : Price D}
    (br : T.Bank r) (latch : Latch d) (duel : Duel bank A)
    (ha : a.Plays bank) (hb : b.Plays bank)
    (hx : Controlled (x.hall p).batch P) (hy : Controlled (y.hall p).batch Q)
    (h : ∀ k, ∃ (i : I) (f : Mor ((u.hall p).wire k) ((x.hall p).wire i)),
      ∀ j m, ((y.hall p).wire j ◁ₐ f).pull (a.ker j i m) = b.ker j k m) :
    CanIssue (presented x p).batch (presented y p).batch (presented u p).batch
      a.swap.batch b.batch bank P Q where
  ordinary := ha.swap.batch
  paid := hb.batch
  xcovers := ha.right.covers
  ycovers := ha.left.covers
  ucovers := hb.right.covers
  reserve := br
  latch := latch
  duel := duel
  xcost := hx
  ycost := hy
  slip := swap_batch_pull a b h

end Stage

public theorem establish_foundation [CanvasLaw] [Test.OperatorLaw] [DayLaw] [CastLaw] :
    Foundation where
  can {K} _ _ {S p l g I U f} _ _ {T H} h {e} x y u _ _ hx hy := by
    obtain ⟨_, ay, ax, _⟩ := h.ready.age
    refine batch_issue x.setup.stage y.setup.stage u.setup.stage e.shared.peel
      e.shared.bank (echoLatch e.toEcho h.inert) (echoDuel e.toEcho)
      (h.plays x y) (h.playsX u y)
      (bare_controlled x ax hx) (bare_controlled y ay hy) ?_
    intro k
    have w : T.R.Wide k.w := k.ok.sel.wide
    obtain ⟨i, σ⟩ := Borealis.Paid.lower x u k ⟨w.1, w⟩
    exact ⟨i, σ.incl, fun j => h.pullX x y u j σ⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
