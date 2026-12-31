module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Book
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampAction
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.WingMeet

/-!
# Positive vane
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.Ambient] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

open Topology Filter

variable (s : Reed A) [A.Valid] [r.M.R.Compatible] [(duo T).Complete]

/-- Positive envelope in primal orientation, on the other side's tape.
Threshold `t` in absolute units. -/
def vane (y : s.Pan X) (w : NNReal) (t : ℝ) :=
  r.veil (s.stamp w y) t

theorem vane_le (y : s.Pan X) (w : NNReal) (t : ℝ) :
    r.vane s y w t ≤ s.stamp w y :=
  Cloud.le _ _ _

theorem vane_mono (y : s.Pan X) (w : NNReal) :
    Monotone (r.vane s y w) :=
  Cloud.mono _ _

theorem vane_rad [s.Stamped] {y : s.Pan X} (hy : s.Woven y) {v w : NNReal}
    (h : v ≤ w) (i) (t : ℝ) :
    r.vane s y v t ≤
      (duo T).pre (A.rad i v.prop w.prop ▷ₐ X) (r.vane s y w t) := by
  rw [← PP.map_le_iff]
  exact r.map_veil _ ((duo T).map_le_iff.mpr (s.stamped.rad h i hy).ge) _

variable [B.Valid] [T.Valid] [ActiveAPI] [r.e.Valid]

theorem vane_cost_le (y : s.Pan X) (w : NNReal) {t : ℝ} (ht : 0 ≤ t) :
    -T.d r.y (r.vane s y w t) ≤ -T.d r.y (s.stamp w y) := by
  rw [← r.book_apply, ← r.book_apply]
  exact Cloud.cost_le _ _ ht

variable [T.ProductLaws]

open _root_.MeasureTheory

theorem vane_integral (y : s.Pan X) (w : NNReal) {c : ℝ} (hc : 0 ≤ c)
    {Z} (h : Z ≤ s.stamp w y) :
    (↑(∫ t in Set.Ioc 0 c, gap Z (r.vane s y w t)) : EReal) ≤ -T.d r.y Z := by
  rw [← r.book_apply]
  exact Cloud.integral_gap _ _ (r.book_nonpos) hc h

variable [SecondCountableTopology T.K] [s.Stamped] [s.M.R.IsDense] [s.M.R.FormComplete]
  [HaveDiagLength]

theorem vane_const (ne : s.y ≠ r.y) {y : s.Pan X} (hy : s.Woven y) (w : NNReal) (t : ℝ) :
    (T.const s.y).mem (r.vane s y w t) :=
  r.veil_const ne.symm (s.stamp_const w hy) _

variable [r.M.R.IsDense] [r.M.R.FormComplete] [GammaAPI] [LevelSourceAPI]
  [s.Leak r] [(drain A).NeBot]
  {x : r.Pan X} {y : s.Pan X} {q G p} {w : NNReal} {t : ℝ} {d : (duo T).pred X}

theorem vane_cover (ne : s.y ≠ r.y) (h : r.Paired s q G p x y)
    (hw : 0 < (w : ℝ)) (hd : r.Win x t d) :
    r.vane s y w t ≤ s.sec w d := by
  obtain ⟨a,ha,_,l⟩ := Cloud.exists_limit (r.book _) (s.stamp w y) t
  have : OrderClosedTopology ((duo T).pred (A.tapeWire w ⊗ₒ X)) :=
    RankMetric.orderClosedTopology _
  refine le_of_tendsto' l fun n =>
    r.positive_inside ne h hw (ha n) hd (r.veil_strong _ _) (Cloud.le _ _ _)
      (r.vane_const s ne h.symm.fits.woven w _)

variable [A.Unit] [s.e.Valid] [s.M.R.Coherent]

/-- Excess rank covers missing sections: the key lower bound for opposite fee. -/
theorem vane_excess (ne : s.y ≠ r.y) (h : r.Paired s q G p x y)
    (hy : (r.turn s p).mass < w) (hd : r.Win x t d) :
    let e := (w:ℝ)*rk d - rk (s.sec w d)
    0 ≤ e ∧
      e ≤ gap (s.stamp w y) (r.vane s y w t) -
        (w:ℝ) * ((duo T).mass X - rk d) + y.colen := by
  have hw := lt_of_le_of_lt (r.turn s p).mass_nonneg hy
  have k := rk_mono (r.vane_cover s ne h hw hd)
  refine ⟨sub_nonneg.mpr (sec_upper d w),?_⟩
  rw [gap, inf_eq_right.mpr (r.vane_le s y w t), s.stamped.rank hy.le h.symm.fits]
  linarith only [k]

/-- Pointwise bound for the potential inequality. -/
theorem vane_gap (ne : s.y ≠ r.y) (h : r.Paired s q G p x y)
    (hy : (r.turn s p).mass < w) (hd : r.Win x t d)
    {z : s.Pan X} {f} (hz : s.Fits f z) (hf : f.mass ≤ w) :
    (w:ℝ)*((duo T).mass X - rk d) - y.colen -
      (z.colen - z.cost (s.M.cut d)) ≤
      gap (s.stamp w y ⊓ s.stamp w z) (r.vane s y w t) :=
  wing_charge h.symm.fits hz hy.le hf
    (r.vane_cover s ne h ((r.turn s p).mass_nonneg.trans_lt hy) hd)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
