module

public import OAI.NumberTheory.Langlands.Rack.LeftEmb.ArkDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-sided estimate in a large window for Ark applications

Compare a point `x` with its dimmed clip at width `w`, both shifted up
by a large `R`. The width becomes `W=w+R`. In this window we separate
out the component outside the dimmer's cap (`C`). After this subtraction,
the shifted clip (`u`) is at one-sided gap ε + tail to the point,
and the point capped at `C` is at one-sided gap tail to it, where

* ε is the negative call of the dimmed point, without clipping;
* tail is the negative call of the shifted point (→0).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Rack.Shade

variable {Y Z : Type*} [Lattice Y] [Ranked Y] [BT Y]
  [Lattice Z] [Ranked Z] [BT Z]
variable {o : Y} {p : Z} (d : BT.Dimmer o p)

def cap (W : PosReal) : Y := (d.emb W ⊤).val.val

theorem le_cap (W : PosReal) : o ≤ cap d W := (d.emb W ⊤).val.lower

theorem cap_le (W : PosReal) : cap d W ≤ shift o W := (d.emb W ⊤).val.upper

theorem cap_shrink {W W' : PosReal} (h : (W' : ℝ) ≤ W) :
    cap d W' = cap d W ⊓ shift o W' := by
  have l := d.layer_emb (show Fits W 0 W' from ⟨le_rfl, by simpa⟩) ⊤
  unfold BTWin.layer at l
  rw [neg_zero, shift_zero, shift_zero, Weight.val_top, RankIcc.val_top,
    BTWin.clip_of_ge (shift_mono_right p h)] at l
  unfold cap
  rw [← l, BTWin.val_val_clip,
    sup_eq_left.mpr (le_inf (d.emb W ⊤).val.lower (le_shift o W'.property.le))]

variable (w R : PosReal)

def raise (u : BTWin p w) : BTWin p (w + R) :=
  ⟨⟨shift u.val.val R,
    (le_shift p R.property.le).trans (shift_mono u.val.lower le_rfl),
    (shift_mono u.val.upper le_rfl).trans_eq (shift_shift ..)⟩⟩

def low (x : Y) : Y :=
  (d.emb (w + R) (raise w R (BTWin.clip p w (d.restrict x)))).val.val

def q (x : Y) : Y := (d.emb w (BTWin.clip p w (d.restrict x))).val.val

theorem low_le_cap (x : Y) : low d w R x ≤ cap d (w + R) :=
  d.le_iff.mpr le_top

theorem shift_q (x : Y) :
    shift (q d w x) R = low d w R x ⊔ shift o R := by
  let z := BTWin.clip p w (d.restrict x)
  have hfit : Fits (w + R) R w := ⟨R.property.le, (add_comm _ _).le⟩
  have h := d.layer_emb hfit (raise w R z)
  change BTWin.clip o w (shift (low d w R x) (-R.val)) =
    d.emb w (BTWin.clip p w (shift (shift z.val.val R) (-R.val))) at h
  rw [shift_shift, add_neg_cancel, shift_zero, BTWin.clip_val_val] at h
  change shift (d.emb w z).val.val R = _
  rw [← h, BTWin.val_val_clip, shift_sup, shift_inf, shift_shift,
    neg_add_cancel, shift_zero, shift_shift, ← Positive.coe_add,
    inf_eq_left.mpr ((low_le_cap d w R x).trans (cap_le ..))]

theorem emb_rk (W : PosReal) (u : BTWin p W) :
    rk (d.emb W u).val.val - rk o = rk u.val.val - rk p := by
  rw [← BTWin.len_eq, ← BTWin.len_eq, d.rk_emb]

theorem rank_shift_q (x : Y) :
    rk (shift (q d w x) R) - rk (low d w R x) = R.val * (BT.mass Y - BT.mass Z) := by
  let z := BTWin.clip p w (d.restrict x)
  have h₁ : rk (q d w x) - rk o = rk z.val.val - rk p := emb_rk d w z
  have h₂ : rk (low d w R x) - rk o = rk (shift z.val.val R) - rk p :=
    emb_rk d (w+R) (raise w R z)
  rw [rk_shift]
  rw [rk_shift] at h₂
  linarith

/-- Facts about the restriction used here. -/
structure Projects : Prop where
  shifts (x : Y) (t : ℝ) : d.restrict (shift x t) = shift (d.restrict x) t
  infs (x y : Y) : d.restrict (x ⊓ y) = d.restrict x ⊓ d.restrict y
  retract (W : PosReal) (u : BTWin p W) : d.restrict (d.emb W u).val.val = u.val.val
  contract (x y : Y) : gap (d.restrict x) (d.restrict y) ≤ gap x y

namespace Projects

variable {d} (hd : Projects d)
include hd

theorem mono : Monotone d.restrict := fun _ _ h =>
  gap_nonpos.mp ((hd.contract ..).trans (gap_nonpos.mpr h))

private theorem rank {W : PosReal} {y : Y} (hy : o ≤ y) (hy' : y ≤ cap d W) :
    rk y - rk o = rk (d.restrict y) - rk p := by
  let z : BTWin o W := ⟨⟨y, hy, hy'.trans (cap_le ..)⟩⟩
  obtain ⟨u, hu⟩ := d.onto (show z ≤ _ from hy')
  have e : (d.emb W u).val.val = y := by rw [hu]
  rw [← e, hd.retract, emb_rk]

theorem gap_eq {W : PosReal} {y z : Y}
    (hy : o ≤ y) (hy' : y ≤ cap d W) (hz : o ≤ z) :
    gap y z = gap (d.restrict y) (d.restrict z) := by
  rw [gap, gap, ← hd.infs]
  linarith [hd.rank hy hy', hd.rank (le_inf hy hz) (inf_le_left.trans hy')]

theorem estimates (x : Y) :
    gap (low d w R x) (shift x R) ≤ gap p (d.restrict x) + gap o (shift x R) ∧
    gap (shift x R ⊓ cap d (w+R)) (low d w R x) ≤ gap o (shift x R) := by
  let y := shift x R ⊓ cap d (w+R)
  let b := y ⊔ o
  have ycap : y ≤ cap d (w+R) := inf_le_right
  have yb : y ≤ b := le_sup_left
  have by_gap : gap b y = gap o (shift x R) := by
    calc
      _ = gap o y := by rw [Langlands.gap_eq, Langlands.gap_eq, sup_eq_left.mpr yb, sup_comm o]
      _ = _ := by
        unfold gap y
        rw [inf_comm (shift x _), ← inf_assoc, inf_eq_left.mpr (le_cap ..)]
  let u := low d w R x
  have ou : o ≤ u := (d.emb _ _).val.lower
  have res_y : d.restrict y = shift (d.restrict x ⊓ shift p w) R := by
    unfold y
    rw [hd.infs, hd.shifts, cap, hd.retract,
      shift_inf, shift_shift]
    rfl
  have res_u : d.restrict u = d.restrict y ⊔ shift p R := by
    rw [res_y, ← shift_sup]
    unfold u low
    rw [hd.retract]
    rfl
  have yu : d.restrict y ≤ d.restrict u := le_sup_left.trans_eq res_u.symm
  constructor
  · refine (gap_anti_right (show y ≤ shift x R from inf_le_left) u).trans ?_
    refine (gap_triangle _ b _).trans (add_le_add ?_ by_gap.le)
    rw [hd.gap_eq ou (low_le_cap ..) le_sup_right]
    refine (gap_anti_right (hd.mono yb) _).trans ?_
    have eq : gap (d.restrict u) (d.restrict y) = gap (shift p R) (d.restrict y) := by
      rw [Langlands.gap_eq, Langlands.gap_eq, sup_eq_left.mpr yu, res_u, sup_comm]
    rw [eq, res_y, gap_shift_shift, gap, inf_comm (d.restrict x), ← inf_assoc,
      inf_eq_left.mpr (le_shift p w.property.le)]
    exact le_rfl
  · refine (gap_mono_left yb u).trans ?_
    rw [hd.gap_eq le_sup_right (sup_le ycap (le_cap ..)) ou]
    exact (gap_anti_right yu _).trans ((hd.contract ..).trans_eq by_gap)

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
variable {j : Y → X} (hj : LeftEmb j)
include hj

omit hd hj in
theorem bill (x : Y) :
    gap (shift (q d w x) R) (low d w R x) = R.val * (BT.mass Y - BT.mass Z) := by
  have le : low d w R x ≤ shift (q d w x) R := by
    rw [shift_q]
    exact le_sup_left
  rw [gap, inf_eq_right.mpr le, rank_shift_q]

theorem charge (x : Y) (a b : X) (ha : j (shift o R) ≤ a)
    (hb : b ≤ j (cap d (w+R))) :
    gap a (j (shift (q d w x) R)) + R.val * (BT.mass Y - BT.mass Z) ≤
      gap a b + (gap b (j (shift x R)) + gap o (shift x R)) := by
  let u := j (low d w R x)
  let v := j (shift (q d w x) R)
  have v_eq : v = u ⊔ j (shift o R) := by
    unfold v
    rw [shift_q, hj.map_sup]
  have g : gap a v + gap v u = gap a u := by
    have av : a ⊔ v = a ⊔ u := by
      rw [v_eq, sup_comm u, ← sup_assoc, sup_eq_left.mpr ha]
    rw [Langlands.gap_eq, Langlands.gap_eq, Langlands.gap_eq,
      sup_eq_left.mpr (show u ≤ v from le_sup_left.trans_eq v_eq.symm), av]
    ring
  have vu : gap v u = R.val * (BT.mass Y - BT.mass Z) :=
    (hj.gaps ..).trans (bill ..)
  change gap a v + _ ≤ _
  rw [← vu, g]
  refine (gap_triangle _ b _).trans (add_le_add le_rfl ?_)
  refine (gap_triangle _ (j (shift x R ⊓ cap d (w+R))) _).trans (add_le_add ?_ ?_)
  · rw [hj.map_inf, inf_comm, gap, ← inf_assoc, inf_eq_left.mpr hb]
    exact le_rfl
  · exact (hj.gaps ..).le.trans (hd.estimates w R x).2
