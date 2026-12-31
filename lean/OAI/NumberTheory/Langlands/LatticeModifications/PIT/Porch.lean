module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Temper
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Hearth
public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk.Thread
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingTender
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.FusingFuse

/-!
# Packet foundation certificate

Turn the marked foot estimate into **absolute** agreement of the
`Office` claim & the reader (pin), not just agreement up to
o(1) *short* gauge.

This also supplies the stops certificate from a term-level
criterion.
-/

@[expose] public section

/-!
## Aggregating marked estimates

Used in P5 EP vertical alignment, to move from:

* an absolute-length estimate on authenticated receipts for a term (a word),
  relative to a marker, all choices and marker paths;

to:

* an absolute-length estimate on claims for a packet.

Abstract formulation: add any extra context varying by term (e.g., receipts),
and let the packet error be the weighted (rank auxiliary) sum of term errors.
Empty packets allowed.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I} {x : Qty} {a : Batch M.N}

lemma Swarm.funnel (h : Swarm s x a) (g : s.Adjusted)
    {X : I → Type} (spare : ∀ i, Nonempty (X i))
    (r : ∀ i, (a i).idx → X i)
    (fee : ∀ i, Tokens → X i → ℝ)
    (d : I → ℝ)
    (hd : ∀ᶠ i in s.U.f, d i =
      ∑ j, (M.bench i).rank ((a i).term j).aux * fee i (a.words i j) (r i j))
    (pay : ∀ A m (z : ∀ i, X i), Mark s x A m → RoleSpare s.U A →
      (∀ᶠ i in s.U.f, ∃ j, a.words i j = A i ∧ r i j = z i) →
      Tendsto (fun i => fee i (A i) (z i) / s.unit m i) s.U.f (𝓝 0)) :
    Tendsto d s.U.f (𝓝 0) := by
  obtain ⟨m,t⟩ := h.floats
  have prices : UniformBill s.U
      (fun i j => fee i (a.words i j) (r i j) / (s.s i).unit (m i j)) 0 := by
    let sample := fun i j => (a.words i j, m i j, r i j)
    refine UniformBill.select sample
      (fun i x => fee i x.1 x.2.2 / (s.s i).unit x.2.1) ?_ (fun i => ?_)
    · intro c hc
      have e : ∀ᶠ i in s.U.f, ∃ j, a.words i j = (c i).1 ∧
          m i j = (c i).2.1 ∧ r i j = (c i).2.2 := by
        filter_upwards [hc] with i ⟨j,hj⟩
        refine ⟨j, ?_⟩
        rw [← hj]
        exact ⟨rfl,rfl,rfl⟩
      obtain ⟨mk,sp⟩ := t.roll g (fun i => (c i).1) (fun i => (c i).2.1)
        (e.mono fun _ ⟨j,u,v,_⟩ => ⟨j, Prod.ext u v⟩)
      exact pay _ _ (fun i => (c i).2.2) mk sp
        (e.mono fun _ ⟨j,u,_,v⟩ => ⟨j,u,v⟩)
    · infer_instance
  have w : Tender s.U (Stamping.mass s m)
      (fun i j => fee i (a.words i j) (r i j) / (s.s i).unit (m i j)) d := by
    refine ⟨t.bound, ?_⟩
    filter_upwards [hd] with i e
    refine ⟨fun j => (M.bench i).rank ((a i).term j).aux * (s.s i).unit (m i j),
      fun j => mul_nonneg (Bench.rank_nonneg ..) (Scale.unit_pos ..).le, rfl, ?_⟩
    rw [e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm (_ / _), div_mul_cancel₀ _ (Scale.unit_pos ..).ne']
  simpa using w.uniform prices

/-- A two-cut comparison in an air from an annual token bill.
The air's factor (times $1/u$) is used to assess marked words. -/
lemma Swarm.funnel_shard (h : Swarm s x a) (g : s.Adjusted)
    [Serre.Available.{0}] {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    {n : Bulk s.U C} {X : ∀ i, C i}
    {u v : ∀ i, Sb (X i)}
    (bill : I → Tokens → ℝ)
    (annual : ∀ᶠ i in s.U.f, gap (u i) (v i) =
      ∑ j, (M.bench i).rank ((a i).term j).aux * bill i (a.words i j))
    (pay : ∀ A m, Mark s x A m → RoleSpare s.U A →
      (∀ᶠ i in s.U.f, ∃ j, a.words i j = A i) →
      Tendsto (fun i => (n.factor i * bill i (A i)) / s.unit m i) s.U.f (𝓝 0)) :
    n.shard u ≤ n.shard v := by
  apply (n.sub_le_iff (n.obj X) u v).mpr
  apply h.funnel g (X := fun _ => Unit) (fun _ => inferInstance) (fun _ _ => ())
    (fun i A _ => n.factor i * bill i A)
  · filter_upwards [annual] with i e
    rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · exact fun A m _ mk sp e => pay A m mk sp
      (e.mono fun _ ⟨j,h,_⟩ => ⟨j,h⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-!
## Amplification of the foot defect through annual packets

Used in upgrading the marked foot estimate, a word input from P5 EP,
to stops & absolute agreement with claims, a packet certificate.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {J : Type} [Fintype J]

lemma Cable.assess_defect {C : Ac.{0}} [Abel C] {X : J → C} {x : C}
    (c : Cable X x) (s t : ∀ j, Sb (X j))
    {G : Type*} [AddCommMonoid G] [PartialOrder G] (l : Length C G) :
    l ((c.cut s).defect (c.cut t)) = ∑ j, l ((s j).defect (t j)) := by
  have h : ∀ s, c.seam.Cut s (c.cut s) := c.seam_cut
  obtain ⟨e⟩ := (h s).defect_iso (h t)
  rw [← l.iso e]
  exact l.apply_bipro _

lemma gap_eq_bill {C : Ac.{0}} [Abel C] [Measured C] {x : C} (s t : Sb x) :
    gap s t = len C (s.defect t) := by
  rw [s.gap_eq_rk, Length.rk, Mor.range_seq, Sb.range_incl]
  rfl

lemma Cable.gap_cut {C : Ac.{0}} [Abel C] [Measured C] {X : J → C} {x : C}
    (c : Cable X x) (s t : ∀ j, Sb (X j)) :
    gap (c.cut s) (c.cut t) = ∑ j, gap (s j) (t j) := by
  simp_rw [gap_eq_bill]
  exact c.assess_defect ..

lemma Film.force_foot {p : Film} {x y : p.C} (f : Mor x y) (n) :
    f.push (p.foot x n) ≤ p.foot y n := by
  rw [Film.foot, ← Mor.range_seq, ← p.force_natural]
  exact Mor.range_seq_le ..

lemma Cable.foot_cut {p : Film} {X : J → p.C} {x : p.C} (c : Cable X x) (n) :
    c.cut (fun j => p.foot (X j) n) = p.foot x n :=
  c.cut_eq.mpr ⟨fun _ => Film.force_foot _ _, fun _ => Film.force_foot _ _⟩

namespace Lamp.Good

variable {B : Bench} {p : Lamp B} (h : p.Good)
include h

lemma force_wr (X E : B.N) (n) :
    p.eye.active.wr (p.film.force (p.eval X) n) E =
      p.film.force (p.eval (X ⊗ₒ E)) n := by
  induction n with
  | zero => rw [Film.force, Film.force]; exact Active.wr_aid ..
  | succ n ih =>
    have step : p.eye.active.wr (p.film.depth (p.eval X)) E =
        p.film.depth (p.eval (X ⊗ₒ E)) := (h.wr _ _).symm
    rw [Film.force, Film.force, Active.wr_seq, step, ih]

lemma foot_wr (X E : B.N) (n) :
    p.wr (p.film.foot (p.eval X) n) E =
      p.film.foot (p.eval (X ⊗ₒ E)) n := by
  rw [Film.foot, h.bright.wr_range, h.force_wr]

end Lamp.Good

/-- Absolute cost for the foot falling outside a cut. -/
noncomputable abbrev Film.crack (p : Film) (n : ℕ) {x : p.C} (s : Sb x) : ℝ :=
  p.value ((p.foot x n).defect s)

lemma Cable.assess_crack {p : Film} {X : J → p.C} {x : p.C}
    (c : Cable X x) (n) (s : ∀ j, Sb (X j)) :
    p.crack n (c.cut s) = ∑ j, p.crack n (s j) := by
  unfold Film.crack Film.value
  rw [← c.foot_cut, c.assess_defect, Finset.mul_sum]

lemma Lamp.Good.crack_wr {B : Bench} {p : Lamp B} (h : p.Good)
    {X : B.N} (s : p.Cut X) (E : B.N) (n) :
    p.film.crack n (p.wr s E) = B.rank E * p.film.crack n s := by
  unfold Film.crack Film.value
  erw [← h.foot_wr, h.len_defect_wr, ← mul_assoc]
  exact mul_comm ..

variable {I : Type} {M : Machine I} {p : Lamps M} {i : I}
  {q : Pkt (M.N i) Grade}

lemma Dial.assess_crack {A : J → Tokens} {X : J → M.N i}
    (d : Dial M i q A X) (P : Plate p) (r) (g : (p i).Good) (n) :
    (p i).film.crack n (P.packet i q r) =
      ∑ j, (M.bench i).rank (X j) *
        (p i).film.crack n (P.signed i (A j) (r (d.idx j))) := by
  rw [← d.cord_cut g.bright, Cable.assess_crack]
  exact Finset.sum_congr rfl fun j _ => g.crack_wr ..

lemma Plate.assess_crack (P : Plate p) (r) (g : (p i).Good) (n)
    (e : ∀ j, deg (word (q.term j)) = (q.term j).g) :
    (p i).film.crack n (P.packet i q r) =
      ∑ j, (M.bench i).rank (q.term j).aux *
        (p i).film.crack n (P.signed i (word (q.term j)) (r j)) :=
  (Dial.basic e).assess_crack P r g n

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-! ## Foot to stops and absolute claims -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Topology

variable {I D : Type} {M : Machine I} {p : Lamps M}

/-- Term condition. A depth exponent such that for a word (even with
roles) at the given mark and any auth path, the signed plate contains
the foot in the absolute sense (relative to that marker). -/
def Plate.Roast (P : Plate p) (s : Station I) (x : Qty) : Prop :=
  ∃ n : ℕ, ∀ A m, Mark s x A m → RoleSpare s.U A →
    ∀ (r : ∀ i, Slip M i), (∀ᶠ i in s.U.f, (r i).Valid (A i)) →
      Tendsto (fun i => (p i).film.crack n (P.signed i (A i) (r i)) / s.unit m i)
        s.U.f (𝓝 0)

variable [Serre.Available.{0}]

/-- Packet certificate. -/
structure Office.Stout (o : Office M D) (s : Station I) (x : Sheet M.N D) : Prop
    extends o.Tight s x where
  claim (k) {r : Receipts M x.box} (hr : Receipts.Valid s.U r) :
    o.ridgeCut s x k = PIT.ridge.sub s.U o.ink ((o.rate x k).claim r)

namespace ridge

variable (U : UFrame I) (q : I → Film) {X : ∀ i, (q i).C}

/-- Footed in the absolute sense (not literally year by year). -/
def Warm (T : ∀ i, Sb (X i)) :=
  ∃ n, sub U q (fun i => (q i).foot (X i) n) ≤ sub U q T

variable {U q} {S T : ∀ i, Sb (X i)}

lemma Warm.lift (w : Warm U q T) (h : cut U q S ≤ cut U q T) :
    sub U q S ≤ sub U q T := by
  obtain ⟨n,l⟩ := w
  have e : sub U q (fun i => T i ⊔ (q i).foot (X i) n) = sub U q T :=
    (ULPlan.sub_sup ..).trans (sup_of_le_left l)
  rw [← e]
  exact ridge.lift ⟨n, Eventually.of_forall fun _ => le_sup_right⟩
    (h.trans (reduce e.ge))

end ridge

variable {s : Station I}

lemma Plate.Roast.warm (adj : s.Adjusted) {x : Qty} {a : Batch M.N}
    (sw : Swarm s x a) {P : Plate p} (w : P.Roast s x)
    (g : ∀ᶠ i in s.U.f, (p i).Good)
    {r : Receipts M a} (hr : Receipts.Valid s.U r) :
    ridge.Warm s.U (fun i => (p i).film) (P.claim r) := by
  obtain ⟨n,h⟩ := w
  refine ⟨n, (ridge.le_iff ..).mpr ?_⟩
  refine sw.funnel adj (fun _ => ⟨⟨∅,∅,0⟩⟩) r
    (fun i A t => (p i).film.crack n (P.signed i A t)) _ ?_ ?_
  · obtain ⟨_,_,hw⟩ := sw.width
    filter_upwards [g,hw] with i g u
    exact P.assess_crack (r i) g n (fun j => (u j).1)
  · intro A m z mk sp e
    refine h A m mk sp z ?_
    filter_upwards [hr,e] with i v ⟨j,a,b⟩
    rw [← a, ← b]
    exact v j

lemma Office.Rules.stout {o : Office M D} {x : Sheet M.N D} (h : o.Rules s x)
    (adj : s.Adjusted) (sw : Swarm s x.tag.width x.box)
    (g : ∀ᶠ i in s.U.f, (o.lamp i).Good)
    (w : ∀ k, (o.rate x k).Roast s x.tag.width) :
    o.Stout s x := by
  have tight : o.Tight s x := by
    obtain ⟨n,l⟩ := (w true).warm adj sw g h.auth
    exact ⟨h,n,ridge.reduce l⟩
  refine ⟨tight, ?_⟩
  intro k r hr
  have e : ridge.cut s.U o.ink (fun i => (o.pin s x i).cut k) =
      ridge.cut s.U o.ink ((o.rate x k).claim r) :=
    (tight.cut k).trans (h.airClaim_eq k hr).symm
  exact le_antisymm (((w k).warm adj sw g hr).lift e.le) (ridge.lift (o.footed s x k) e.ge)

namespace Office

variable {o : Office M D} {x : Sheet M.N D}
  {L : I → Heart} {n : Coat.Air s.U L} {q : Coat.Paper M.R}
  (d : q.Storage)
  (v : Coat.Reel (fun i => (o.lamp i).eye) (ridge s.U o.ink) q n)

/-- Rims for the turned reader. -/
lemma Stout.rim (h : o.Stout s x) (b : Bool) {r : Receipts M x.box}
    (hr : Receipts.Valid s.U r) :
    (v.q ((o.kiosk s d).strip x)).rim b =
      n.plan.sub (v.ambient ((o.kiosk s d).strip x)) (fun i =>
        (v.film i).wash _ ((((o.kiosk s d).sleeve x).base i).q.pull ((o.rate x b).claim r i))) := by
  apply ((o.kiosk s d).sleeve x).rim_from v b ((o.rate x b).claim r)
  change (o.ridgeSq s x).rim b = _
  cases b
  · exact (o.ridge_hi _ _).trans (h.claim _ hr)
  · exact (o.ridge_lo _ _).trans (h.claim _ hr)

end Office
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-!
## Raw plate to signed crack

For use with a raw blanket input (plate cut contains a foot) and
minted slip absolute deficiency estimate.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

lemma gap_univ {C : Ac.{0}} [Abel C] [Measured C] {X : C} (s : Sb X) :
    gap ⊤ s = len C s.quot := by
  rw [gap_eq_bill, Sb.defect, Mor.push_top, s.proj_epic.range]
  exact (len _).sb_top _

lemma Film.crack_push {p : Film} {X Y : p.C} {s : Sb X} {n : ℕ}
    (h : p.foot X n ≤ s) (f : Mor X Y) :
    p.crack n (f.push s) ≤ p.value f.range.quot := by
  have k : (p.force Y n).push f.range ≤ f.push s := by
    rw [← Mor.range_seq, p.force_natural, Mor.range_seq]
    exact f.push_mono h
  unfold crack value
  rw [← gap_eq_bill, ← gap_univ]
  apply mul_le_mul_of_nonneg_left _ p.pos.le
  refine (gap_anti_right k _).trans ?_
  simpa only [Mor.push_top] using (p.force Y n).gap_push ⊤ f.range

lemma Plate.roast_of_cover {I : Type} {M : Machine I} {p : Lamps M}
    {s : Station I} {x : Qty} {P : Plate p} (n : ℕ)
    (foot : ∀ᶠ i in s.U.f, ∀ B, (p i).film.foot _ n ≤ P.cut i B)
    (d : ∀ A m, Mark s x A m → RoleSpare s.U A →
      ∀ (r : ∀ i, Slip M i), (∀ᶠ i in s.U.f, (r i).Valid (A i)) →
        Tendsto (fun i =>
          (p i).film.value ((p i).eye.map ((r i).map (A i))).range.quot / s.unit m i)
          s.U.f (𝓝 0)) :
    P.Roast s x := by
  refine ⟨n, fun A m mk sp r ok => ?_⟩
  apply squeeze_zero' _ _ (d A m mk sp r ok)
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Film.value_nonneg ..) (Scale.unit_pos ..).le
  · filter_upwards [foot] with i hi
    exact div_le_div_of_nonneg_right (Film.crack_push (hi _) _) (Scale.unit_pos ..).le

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
