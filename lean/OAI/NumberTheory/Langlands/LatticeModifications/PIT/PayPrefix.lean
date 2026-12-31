module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StitchLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RaiseKit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dyed
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MixerLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SingletonMix
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Seam
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Prismatic

/-!
# Paying after prefixed packets

A test of a wage at marker scale uses prefix by one word (no auxiliary).
This suffices for prefix by any marked context. Sew the year-wise maps
and prices exactly, then accumulate costs with ballast ranks.

Also initial location rules at wards.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I} {o : Office M D}

theorem Subtle.trans {p : Lamps M} {X : ∀ i, (p i).C} {U V W : ∀ i, Sb (X i)}
    (h : Subtle s p U V) (k : Subtle s p V W) : Subtle s p U W := by
  change Tendsto (fun i => (p i).gap (U i) (W i)) _ _
  exact squeeze_zero (fun _ => Lamp.gap_nonneg ..)
    (fun i => (p i).gap_triangle _ (V i) _)
    (add_zero (0:ℝ) ▸ Tendsto.add h k)

theorem Ward.rules [AddCommGroup D] {h : Heading D ι} {B}
    (w : Ward s o.duo h B) (rc : Reckons s o.lamp)
    {p} (u : Valuable s h p) : o.Rules s p := by
  have a := u.swarm.forms w.toAnchor.wealth
  have r := rc u.swarm a
  have z := w.rates.zone u.live
  refine ⟨a,r.order (w.rates.low z),?_,?_,r.bound (w.rates.bounded u.live)⟩
  · intro k
    rw [Bool.or_false]
    exact (w.protect z k).tight u.swarm u.swarm _
  · have c : Compat s o.lamp.τ := .of_forall fun i => (w.full i).toGood.wr
    exact (r.push _ c).2.trans (r.order (w.rates.kill u.live))

namespace Viewer

variable (v : Viewer M) {a b : Batch M.N} (f : MX M a b) (P Q : Plate v.lamp)

/-- Gap when run with one prefixed word. -/
def tip (i : I) (A : Tokens)
    (r : ((M.perch i A).mul (a i)).idx → Slip M i)
    (t : ((M.perch i A).mul (b i)).idx → Slip M i) :=
  (v.lamp i).gap
    (((v.lamp i).eye.map (M.fire i ((f.val i (v.mask i)).wl (M.perch i A)))).push
      (P.packet i _ r)) (Q.packet i _ t)

variable {c : Batch M.N} (r : Receipts M (c.mul a)) (t : Receipts M (c.mul b))

/-- Tip for a cargo cell and its own list of receipts. -/
def tipJar (i : I) (j : (c i).idx) :=
  v.tip f P Q i (word ((c i).term j))
    (fun k => r i (j,k.2)) (fun k => t i (j,k.2))

theorem tips (i : I) (l : (v.lamp i).Full)
    (e : ∀ j, deg (word ((c i).term j)) = ((c i).term j).g) :
    (v.lamp i).gap ((v.map (f.wl c) i).push (P.claim r i)) (Q.claim t i) =
      ∑ j, v.tipJar f P Q r t i j * (M.bench i).rank ((c i).term j).aux := by
  let d := Dial.basic e
  obtain ⟨w⟩ := l.runs
  exact l.mix_gap
    ((d.seamStitch_arrow w (f.val i (v.mask i))).push (d.seamStitch_cut P _ w l.bright (r i)))
    (d.seamStitch_cut Q _ w l.bright (t i))

private theorem receipt (i : I) (j : (c i).idx)
    (h : ∀ k, (r i k).Valid (word (((c i).mul (a i)).term k)))
    (A) (e : deg A = ((c i).term j).g)
    (k : ((M.perch i A).mul (a i)).idx) :
    (r i (j,k.2)).Valid (word (((M.perch i A).mul (a i)).term k)) := by
  change (r i (j,k.2)).Valid (undeg (deg A + ((a i).term k.2).g))
  rw [e]
  exact h _

def CoinsOut (s : Station I) (c : Batch M.N) (m : I → Marker) :=
  ∀ A : I → Tokens, Picks s.U c.words A →
    ∀ (r : Receipts M ((Batch.text M A).mul a)) (t : Receipts M ((Batch.text M A).mul b)),
    Receipts.Valid s.U r → Receipts.Valid s.U t →
    Ble s v.lamp m (fun i => (v.map (f.wl _) i).push (P.claim r i)) (Q.claim t)

variable {v f P Q} {m : I → Marker}
variable (e : ∀ᶠ i in s.U.f, ∀ j, deg (word ((c i).term j)) = ((c i).term j).g)

include e
theorem CoinsOut.bound (h : v.CoinsOut f P Q s c m)
    (ur : Receipts.Valid s.U r) (ut : Receipts.Valid s.U t) (δ : ℝ) (pos : 0 < δ) :
    ∀ᶠ i in s.U.f, ∀ j, v.tipJar f P Q r t i j ≤ δ * s.unit m i := by
  let (i : I) : Nonempty (Slip M i) := ⟨⟨∅,∅,0⟩⟩
  refine Picks.transfer (fun i j => (c.words i j,
      (fun k : (a i).idx => r i (j,k)), (fun k : (b i).idx => t i (j,k))))
    (fun i z => v.tip f P Q i z.1 (fun k => z.2.1 k.2) (fun k => z.2.2 k.2)
      ≤ δ * s.unit m i) ?_
  intro z g
  let A i := (z i).1
  have pick : Picks s.U c.words A := g.mono fun _ ⟨j,w⟩ => ⟨j,congrArg Prod.fst w⟩
  let u : Receipts M ((Batch.text M A).mul a) := fun i k => (z i).2.1 k.2
  let w : Receipts M ((Batch.text M A).mul b) := fun i k => (z i).2.2 k.2
  have uu : Receipts.Valid s.U u := by
    filter_upwards [g,e,ur] with i ⟨j,p⟩ l q k
    rw [show u i k = r i (j,k.2) from congrArg (fun x => x.2.1 k.2) p.symm]
    exact receipt r i j q (A i) ((congrArg (fun x => deg x.1) p.symm).trans (l j)) k
  have ww : Receipts.Valid s.U w := by
    filter_upwards [g,e,ut] with i ⟨j,p⟩ l q k
    rw [show w i k = t i (j,k.2) from congrArg (fun x => x.2.2 k.2) p.symm]
    exact receipt t i j q (A i) ((congrArg (fun x => deg x.1) p.symm).trans (l j)) k
  have d := Tendsto.eventually (h A pick u w uu ww) (ge_mem_nhds pos)
  exact d.mono fun i b => (div_le_iff₀ (s.unit_pos m i)).mp b

theorem CoinsOut.sends (h : v.CoinsOut f P Q s c m)
    (l : ∀ i, (v.lamp i).Full)
    (mass : ∃ u, ∀ᶠ i in s.U.f, weight M c i * s.unit m i ≤ u) :
    ((f.wl c).tape v.mask).Sends s P Q := by
  intro r t ur ut
  change Tendsto (fun i =>
    (v.lamp i).gap ((v.map (f.wl c) i).push (P.claim r i)) (Q.claim t i)) _ _
  obtain ⟨u,b⟩ := mass
  let U := max u 0 + 1
  have p : 0 < U := add_pos_of_nonneg_of_pos (le_max_right ..) one_pos
  refine tendsto_order.mpr ⟨fun _ z => .of_forall fun i => z.trans_le (Lamp.gap_nonneg ..), ?_⟩
  intro ε d
  have ep := div_pos d p
  filter_upwards [CoinsOut.bound r t e h ur ut _ ep, b, e] with i g j k
  rw [v.tips f P Q r t i (l i) k]
  calc
    _ ≤ weight M c i * (ε / U * s.unit m i) := by
      change _ ≤ (∑ _, _) * _
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (g j) ((M.bench i).rank_nonneg _)
    _ = ε / U * (weight M c i * s.unit m i) := mul_left_comm ..
    _ < ε / U * U := mul_lt_mul_of_pos_left
      ((j.trans (le_max_left ..)).trans_lt (lt_add_one _)) ep
    _ = ε := div_mul_cancel₀ _ p.ne'

end Viewer

theorem Picks.use {a : Batch M.N} {A} (g : Picks s.U a.words A) :
    ∀ᶠ i in s.U.f, A i ⊆ a.use i := by
  filter_upwards [g] with i ⟨j,t⟩
  rw [← t]
  exact a.subset_use ..

theorem Marked.chosen {m} {p : Sheet M.N D} (h : Marked s m p) (k : s.Adjusted)
    (white : s.F.White p.tag.width) {A} (g : Picks s.U p.box.words A) :
    Mark s p.tag.width A m where
  white := white
  width := by
    apply (Near.from_approach h.approaches k.pad).congr_width
    filter_upwards [g,h.term] with i ⟨j,t⟩ u
    rw [← t]
    exact (u j).2.symm
  allowed := h.allowed.mono g.use
  marked := by
    filter_upwards [g,h.badge] with i ⟨j,t⟩ u
    rw [← t]
    exact ⟨u.1 j,u.2.1.1⟩
  gate := h.badge.mono fun _ u => u.2.2
  trim := k.trim _ ((h.regular.mono g.use).spare)

theorem Ward.raisin [AddCommGroup D] {h : Heading D ι} {B}
    (w : Ward s o.duo h B) (rc : Reckons s o.lamp) : Raisin s o h where
  rules := w.rules rc
  gild := w.coGild
  paid {k} {p} {f} pays _ x ox use a z b := by
    have m := ox.marked
    refine Viewer.CoinsOut.sends (v:=o.toViewer)
      (m.term.mono fun _ t j => (t j).1) ?_ w.full m.mass
    intro A g r t ur ut
    exact pays.pay z A _ (m.chosen w.toAdjusted (w.rates.white z) g)
      (m.regular.mono g.use) ⟨((ox.fresh use).and g.use).mono fun _ d => d.1.mono_left d.2,
        use.2⟩ b r t ur ut

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
