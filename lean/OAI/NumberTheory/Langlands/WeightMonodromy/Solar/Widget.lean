module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Harvest
public import OAI.NumberTheory.Langlands.Bose.UpgradePair
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Joint
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorConnect
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Elementary upgrade terminals

One widget consists of a label marker and one lens on y. Quote its
costs in terms of the exposure profile after the upgrade. Two uses:
(1) booster when replacing at common marker in any background;
(2) connector revenue for two widgets at ordered marks, using the
exact baseline.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor _root_.MeasureTheory

structure Widget where
  mark : ℝ
  lens : Lens Space
  credit : ℝ

namespace Widget

variable {I R : Type} [CommRing R] [Finite I]

def line (m : ℝ) (z : Space) := m * z.fst

def Valid (w : Widget) (f : Space → ℝ) : Prop := w.lens.Upgrade (line w.mark) f

def raw (w : Widget) (b : ℝ) (y : I → R) : Sheet Space (I → R) :=
  label (pt w.mark 0) id * w.lens.sheet b y

def draw (w : Widget) (b : ℝ) (y : I → R) :=
  (w.raw b y).shift (-(w.credit + w.mark * logCard I))

lemma support_draw (w : Widget) (b : ℝ) (y : I → R) (z)
    (hz : z ∈ (w.draw b y).support) :
    z = pt w.mark 0 ∨ z ∈ w.lens.sites := by
  classical
  let s := insert (pt w.mark 0) w.lens.sites.toFinset
  have h : (w.draw b y).support ⊆ s := by
    rw [draw, Sheet.support_shift]
    exact Sheet.support_mul
      (support_label (Finset.mem_insert_self ..))
      (w.lens.support_sheet (by simp +contextual [s]))
  simpa only [s, Finset.mem_insert, List.mem_toFinset] using h hz

lemma burn (w : Widget) (P : Port R) (t : P.T.Tag) (b : ℝ) (y : I → R) :
    P.burn t (w.draw b y) = w.draw b (P.cast t ∘ y) := by
  let e : (I → R) →+* (I → P.K) := RingHom.pi (fun i => (P.cast t).comp (Pi.evalRingHom _ i))
  rw [draw, draw, Port.burn_shift]
  suffices (w.raw b y).map e = w.raw b (e y) from congrArg (Sheet.shift · _) this
  rw [raw, raw, Sheet.map_mul_hom, Lens.map_sheet]
  exact congrArg (· * _) (map_label _ _ (P.cast t) id)

def jump (w : Widget) (d : ℝ) : Widget where
  mark := d + w.mark
  lens := w.lens.translate (pt d 0)
  credit := w.credit

lemma draw_jump (w : Widget) (d b : ℝ) (y : I → R) :
    (w.jump d).draw b y = last d (w.draw b y) := by
  have h : pt d 0 + pt w.mark 0 = pt (d+w.mark) 0 := by
    change pt (d+w.mark) (0 + 0) = _
    rw [add_zero]
  simp only [draw, jump, Lens.sheet_translate, raw, last, Sheet.place_shift, Sheet.place_mul,
    place_label, h, Sheet.shift_shift]
  congr 1
  ring

variable {w w' : Widget} {f g : Space → ℝ}

lemma Valid.jump (h : w.Valid f) (d : ℝ) : (w.jump d).Valid (fun z => d * z.fst + f z) := by
  unfold Valid line
  simpa only [Widget.jump, line, inner_jump, add_mul] using
    Lens.Upgrade.translate (pt d 0) h

section
variable {K : Type} [Field K] {p : Price Space K} {τ b} {s : Back Space K (I → K)}
  (H : ReadLaw p τ b s) {y : I → K} (hy : ∀ i, τ.abs (y i) ≤ 1)
include H hy

lemma marker (m : ℝ) : Reads p b s (label (pt m 0) id) y (line m) := by
  have hd : ∀ i, τ.charge (y i) ≤ ↑(-0 / b) := fun i => by
    simpa only [Tariff.charge_le_iff, neg_zero, zero_div, WithBot.coe_zero, Tariff.size_zero]
      using hy i
  rw [show line m = aff (pt m 0,0) by ext; simp [line, aff, mul_comm]]
  exact H.label_read' (pt m 0) id y (fun _ _ => congrArg y) 0 hd

def spend (b : ℝ) (f g : Space → ℝ) : ℝ :=
  ∫ z, max (f z) (g z) - g z ∂beta b

lemma bill_replace (hf : w.Valid f) (hg : w'.Valid g) (e : w.mark = w'.mark) :
    Bose.bill p s (w.raw b y) ≤ Bose.bill p s (w'.raw b y) + ↑(spend b f g) := by
  unfold Valid at hf hg
  have u : line w.mark ≤ g := by rw [e]; exact hg.le
  have r := H.upgrade_read hg (marker H hy _)
  refine le_trans ?_ (H.upgrade_pay (hf.mono u) r).le
  rw [raw, e]
  exact (((H.upgrade_del hg y).del_right _).mul_right _).le

def share (b : ℝ) (m n : ℝ) (f g : Space → ℝ) : ℝ :=
  ∫ z, max (f z) (g z) - max (m*z.fst) (n*z.fst) ∂beta b

lemma bill_pair (hf : w.Valid f) (hg : w'.Valid g) :
    Bose.bill p s (w.raw b y * w'.raw b y) ≤
      Bose.bill p s (label (pt w.mark 0) id * label (pt w'.mark 0) id) +
        ↑(share b w.mark w'.mark f g) := by
  rw [raw, raw, mul_mul_mul_comm, ← Lens.sheet_append]
  exact (H.upgrade_pay (Lens.Upgrade.pair hf hg)
    (H.max ((marker H hy _).right _) ((marker H hy _).left _))).le

end

variable [ReadAPI] [SheetAPI]
variable {K : Type} [Field K] {p : Price Space K} {τ} (hp : p.MetricLaw τ) (hs : τ.side = 0)
variable {b : ℝ} (hb : 0 < b)
include hp hs hb

lemma boost (hf : w.Valid f) (hg : w'.Valid g) (e : w.mark = w'.mark)
    {y : I → K} (hy : ∀ i, τ.abs (y i) ≤ 1) :
    Boost p (w.draw b y) (w'.draw b y) (spend b f g - w.credit + w'.credit) := by
  have h : Boost p (w.raw b y) (w'.raw b y) (spend b f g) :=
    fun s => bill_replace (ReadAPI.law hp hs hb s) hy hf hg e
  apply ((h.move_left hp.toLaw _).move_right hp.toLaw _).mono
  rw [e]
  exact le_of_eq (by ring)

end Widget

namespace Widget

variable {K I : Type} [Field K] [Fintype I]

private lemma rev_zero (p : Price Space K) (x y : Sheet Space (I → K)) :
    rev p 0 x y = Bose.bill p sumBack (x * y) := by
  rw [rev, cost_connect, neg_zero, zero_mul, EReal.coe_zero, add_zero]
  have e : pt 0 0 = 0 := rfl
  rw [e, show ((0 : Space) + ·) = id from funext zero_add, Sheet.place_id]

variable [Nonempty I] [ReadAPI] [ConnectAPI] [SheetAPI]
variable {p : Price Space K} {τ} (hp : p.MetricLaw τ) (hs : τ.side = 0)
  {b : ℝ} (hb : 0 < b)
  {w w' : Widget} {f g : Space → ℝ}
  (hf : w.Valid f) (hg : w'.Valid g)
  {y : I → K} (hy : ∀ i, τ.abs (y i) ≤ 1)
include hp hs hb hf hg hy

lemma pair_zero (hw : w.mark = 0) (hw' : 0 ≤ w'.mark) :
    rev p 0 (w.draw b y) (w'.draw b y) ≤
      ↑(share b 0 w'.mark f g - w.credit - w'.credit) := by
  have e := (ConnectAPI.connectLaw hp hs).origin (I := I) w'.mark
  rw [cost_connect, place_label, add_zero, abs_of_nonneg hw'] at e
  have H := bill_pair (ReadAPI.law hp hs hb sumBack) hy hf hg
  rw [hw, show pt 0 0 = 0 from rfl, e] at H
  rw [draw, draw, Rev.shift_left hp.toLaw, Rev.shift_right hp.toLaw, rev_zero, hw]
  refine (add_le_add_left (add_le_add_left H _) _).trans ?_
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact le_of_eq (by ring)

lemma revenue (hw : w.mark = 0) {d} (hd : d ≤ w'.mark) :
    rev p d (w.draw b y) (w'.draw b y) ≤
      ↑(share b 0 (-d+w'.mark) f (fun z => -d*z.fst + g z) - w.credit - w'.credit) := by
  have e := pair_zero hp hs hb hf (hg.jump (-d)) hy hw (show 0 ≤ -d+w'.mark by linarith)
  rw [draw_jump, Rev.last_eq hp.toLaw, zero_sub, neg_neg] at e
  exact e

end Widget

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
