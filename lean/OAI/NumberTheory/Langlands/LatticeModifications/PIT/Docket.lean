module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Porch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost

/-!
# Price by year dockets

Computing the rims of a specialized sleeve via an honest docket;
an honesty criterion comparing the plate at ordinary marked words.

Uses packet summation as in Porcelain's Roast.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Filter LatticeModifications
open scoped Ac

open Supply
open scoped Topology

variable {I D ι : Type} {M : Machine I} {p : Lamps M}

namespace Lamp

/-- Factor-adjusted *absolute* deficiency (no depth quotient). -/
def flaw {B : Bench} (p : Lamp B) {X : B.N} (s t : p.Cut X) :=
  p.factor * gap s t

lemma flaw_nonneg {B : Bench} (p : Lamp B) {X : B.N} (s t : p.Cut X) :
    0 ≤ p.flaw s t :=
  mul_nonneg p.pos.le (gap_nonneg ..)

lemma flaw_push {B : Bench} (p : Lamp B) {X Y : B.N} (f : B.Arr X Y)
    (s t : p.Cut X) :
    p.flaw ((p.eye.map f).push s) ((p.eye.map f).push t) ≤ p.flaw s t :=
  mul_le_mul_of_nonneg_left (Mor.gap_push ..) p.pos.le

lemma Good.flaw_wr {B : Bench} {p : Lamp B} (h : p.Good) {X : B.N} (s t : p.Cut X)
    (E : B.N) :
    p.flaw (p.wr s E) (p.wr t E) = B.rank E * p.flaw s t := by
  rw [flaw, gap_eq_bill, h.len_defect_wr, ← mul_assoc, flaw, gap_eq_bill]
  ring

end Lamp

lemma Plate.packet_flaw (P Q : Plate p) {i : I} {q : Pkt (M.N i) Grade}
    (r : q.idx → Slip M i) (g : (p i).Good)
    (e : ∀ j, deg (word (q.term j)) = (q.term j).g) :
    (p i).flaw (P.packet i q r) (Q.packet i q r) =
      ∑ j, (M.bench i).rank (q.term j).aux *
        (p i).flaw (P.signed i (word (q.term j)) (r j))
          (Q.signed i (word (q.term j)) (r j)) := by
  rw [← (Dial.basic e).cord_cut g.bright, ← (Dial.basic e).cord_cut g.bright Q]
  unfold Lamp.flaw
  rw [Cable.gap_cut, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => g.flaw_wr _ _ _

variable [Serre.Available.{0}] {s : Station I}

/-- One-sided root estimate in marker units. -/
def Plate.Adjacent (P Q : Plate p) (s : Station I) (x : Qty) : Prop :=
  ∀ A m, OrdMark s x A m →
    Tendsto (fun i => (p i).flaw (P.cut i (A i)) (Q.cut i (A i)) / s.unit m i)
      s.U.f (𝓝 0)

theorem Plate.Adjacent.claim_le {P Q : Plate p} {x} (h : P.Adjacent Q s x)
    (adj : s.Adjusted)
    (g : ∀ᶠ i in s.U.f, (p i).Good)
    {a : Batch M.N} (sw : Swarm s x a) {r : Receipts M a} (hr : Receipts.Valid s.U r) :
    ridge.sub s.U (fun i => (p i).film) (P.claim r) ≤
      ridge.sub s.U (fun i => (p i).film) (Q.claim r) := by
  apply (Bulk.sub_le_iff ..).mpr
  refine sw.funnel adj (fun _ => ⟨⟨∅,∅,0⟩⟩) r
    (fun i A t => (p i).flaw (P.signed i A t) (Q.signed i A t)) _ ?_ ?_
  · obtain ⟨_,_,hw⟩ := sw.width
    filter_upwards [g,hw] with i g u
    exact P.packet_flaw Q (r i) g (fun j => (u j).1)
  · intro A m z mk sp e
    have auth : Auth s A z := by
      filter_upwards [hr,e] with i v ⟨j,a,b⟩
      rw [← a, ← b]
      exact v j
    have l := h _ _ (auth.root adj mk sp).1
    exact squeeze_zero
      (fun i => div_nonneg (Lamp.flaw_nonneg ..) (Scale.unit_pos ..).le)
      (fun i => div_le_div_of_nonneg_right (Lamp.flaw_push ..) (Scale.unit_pos ..).le) l

namespace Office

variable {h : Heading D ι}

abbrev Docket (o : Office M D) := D → Bool → Plate o.lamp

/-- Honest docket: plate recipe usable year by year. -/
def Honest (o : Office M D) (s : Station I) (h : Heading D ι) (d : Docket o) : Prop :=
  ∀ ⦃x⦄, Valuable s h x → ∀ b, ∀ {r : Receipts M x.box}, Receipts.Valid s.U r →
    o.ridgeCut s x b = PIT.ridge.sub s.U o.ink ((d x.tag.yaw b).claim r)

variable {o : Office M D} {d : Docket o}

lemma honest_duo (g : ∀ x, Valuable s h x → o.Stout s x) : o.Honest s h o.duo.cut :=
  fun {_} hx b {_} hr => (g _ hx).claim b hr

theorem Honest.of_adjacent {d' : Docket o} (e : o.Honest s h d)
    (adj : s.Adjusted)
    (g : ∀ᶠ i in s.U.f, (o.lamp i).Good)
    (j : ∀ x a, h.live x a → ∀ b,
      (d a b).Adjacent (d' a b) s x ∧ (d' a b).Adjacent (d a b) s x) :
    o.Honest s h d' := by
  intro x hx b r hr
  obtain ⟨l,r⟩ := j _ _ hx.live b
  exact (e hx b hr).trans (le_antisymm (l.claim_le adj g hx.swarm hr)
    (r.claim_le adj g hx.swarm hr))

variable {x : Sheet M.N D} {L : I → Heart} {n : Coat.Air s.U L} {q : Coat.Paper M.R}
  (ad : q.Storage)
  (v : Coat.Reel (fun i => (o.lamp i).eye) (ridge s.U o.ink) q n)

/-- Rims for the turned reader. -/
lemma Honest.rim (e : o.Honest s h d) (hx : Valuable s h x) (b : Bool)
    {r : Receipts M x.box} (hr : Receipts.Valid s.U r) :
    (v.q ((o.kiosk s ad).strip x)).rim b =
      n.plan.sub (v.ambient ((o.kiosk s ad).strip x)) (fun i =>
        (v.film i).wash _ ((((o.kiosk s ad).sleeve x).base i).q.pull
          ((d x.tag.yaw b).claim r i))) := by
  apply ((o.kiosk s ad).sleeve x).rim_from v b ((d x.tag.yaw b).claim r)
  change (o.ridgeSq s x).rim b = _
  cases b
  · exact (o.ridge_hi _ _).trans (e hx _ hr)
  · exact (o.ridge_lo _ _).trans (e hx _ hr)

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
