module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Wing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.CostTensor

import OAI.NumberTheory.Langlands.WireSys.ArithModel.PanelModel

/-!
# Negative envelope meets another slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

open Arith Bundle Panel

variable {p f : Profile T.K} {x : r.Pan X}

theorem sup_slot (h : (p ⊓ f).mass = 0) (X) : r.slot p X ⊔ r.slot f X = ⊤ := by
  change r.L.slot p _ ⊔ _ = _
  rw [← r.L.slot_inf, eq_top_iff, ← gap_eq_zero, ← colen_eq, Lines.colen_slot, h, zero_mul]

variable [r.M.R.IsDense] [r.M.R.FormComplete]

theorem cost_slot (p : Profile T.K) (Y : (r.M.bundle X).Cut) :
    (r.slot p X).cost Y = p.mass * rk Y := by
  unfold slot Lines.slot
  rw [Curtain.cost, Lines.mass_curtain]

variable {r}

private theorem cost_inequality {x y z : r.Pan X} (b : z.Bound) (hx : z ≤ x) (hy : z ≤ y)
    (Y : (r.M.bundle X).Cut) :
    (x ⊔ y).cost Y + (x ⊓ y).cost Y ≤ x.cost Y + y.cost Y := by
  rw [b.cost_eq hx, b.cost_eq hy, b.cost_eq (le_inf hx hy),
    b.cost_eq (hx.trans le_sup_left)]
  simpa only [sup_idem, inf_idem] using gap_sup_add_gap_inf (z.widen Y) (z.widen Y) x y

theorem cost_inf_slot (hx : r.slot p X ≤ x) (h : (p ⊓ f).mass = 0)
    (Y : (r.M.bundle X).Cut) :
    (x ⊓ r.slot f X).cost Y = x.cost Y + f.mass * rk Y := by
  have b : (r.slot p X ⊓ r.slot f X).Bound := by
    unfold slot
    rw [← r.L.slot_sup]
    exact r.L.bound_slot _ _
  have l : r.slot p X ⊓ r.slot f X ≤ x := inf_le_left.trans hx
  have s := r.sup_slot h X
  apply le_antisymm
  · have u : x ⊔ r.slot f X = ⊤ :=
      top_unique (s.ge.trans (sup_le_sup_right hx _))
    have k := cost_inequality b l inf_le_right Y
    rwa [u, top_cost, zero_add, r.cost_slot] at k
  · have k := cost_inequality b (le_inf l inf_le_right) inf_le_left Y
    have m : x ⊓ r.slot f X ⊓ r.slot p X = r.slot (p ⊔ f) X := by
      rw [inf_right_comm, inf_eq_right.mpr hx]
      exact (r.L.slot_sup p f _).symm
    have a := p.mass_sup_add_mass_inf f
    rw [h, add_zero] at a
    rw [inf_sup_assoc_of_le _ hx, sup_comm, s, inf_top_eq,
      m, cost_slot, a, cost_slot] at k
    linarith only [k]

variable [r.M.R.Coherent]

omit [r.M.R.FormComplete] in
theorem reward_eq (hx : x.Bound) (t : ℝ) (Y : (r.M.bundle X).Cut) :
    x.bundle.degree.net (-t) Y =
      (r.M.bundle X).d Y + ↑(-x.cost Y + t * rk Y : ℝ) := by
  rw [← Degree.reward_eq_net, Degree.reward, x.bundle.degree_apply, hx.d_bundle,
    EReal.coe_add, EReal.coe_neg, ← add_assoc]
  rfl

private theorem net_inf_slot (hx : r.Fits p x) (h : (p ⊓ f).mass = 0)
    (t : ℝ) (Y : (r.M.bundle X).Cut) :
    (x ⊓ r.slot f X).bundle.degree.net (-(t+f.mass)) Y =
      x.bundle.degree.net (-t) Y := by
  rw [reward_eq (hx.bound.inf (r.L.bound_slot f _)), reward_eq hx.bound, cost_inf_slot hx.le h]
  ring_nf

theorem bud_inf_slot (hx : r.Fits p x) (h : (p ⊓ f).mass = 0) (t : ℝ) :
    r.bud (x ⊓ r.slot f X) (t+f.mass) = r.bud x t := by
  rw [bud, bud, Degree.profit, Degree.profit]
  exact congrArg EReal.toReal (iSup_congr (net_inf_slot hx h t))

variable {d : (duo T).pred X} {t : ℝ}

theorem win_inf_slot (hx : r.Fits p x) (h : (p ⊓ f).mass = 0) (w : r.Win x t d) :
    r.Win (x ⊓ r.slot f X) (t+f.mass) d := by
  unfold Win Degree.IsOpt
  rw [net_inf_slot hx h, ← bud, bud_inf_slot hx h]
  exact w

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [GammaAPI]
  [HaveDiagLength] [A.Valid] [A.Unit] [r.e.Valid] [r.Stamped] [r.Fledged]
  {q : LieQuotient T.K}

theorem wing_meet (hx : r.Fits p x) (hr : r.Ready x)
    (h : (p ⊓ f).mass = 0) (hf : Native q f) (wt : r.Win x t d)
    (ht : 0 < t) {w : NNReal} (hw : t+f.mass ≤ w) :
    r.wing x d w ⊔ r.stamp w (r.slot f X) = r.stamp w (r.red f d) := by
  apply eq_of_le_of_rk_ge
  · exact sup_le (inf_le_left.trans (r.sec_red w f d))
      (r.stamp_mono w (r.woven_slot _ _) (r.woven_red _ _) (r.L.slot_le_redSlot ..))
  have a : r.wing x d w ⊓ r.stamp w (r.slot f X) = r.wing (x ⊓ r.slot f X) d w := by
    rw [wing, wing, inf_assoc, r.stamped.inf w hx.woven (r.woven_slot f X)]
  have wf : f.mass ≤ w := by linarith
  have tw : t ≤ w := by linarith [f.mass_nonneg]
  have k := rk_sup_add_rk_inf (r.wing x d w) (r.stamp w (r.slot f X))
  rw [a, r.rk_wing hr wt ht tw, r.rk_wing (hr.inf (r.ready_slot hf X))
    (win_inf_slot hx h wt) (add_pos_of_pos_of_nonneg ht f.mass_nonneg) hw,
    bud_inf_slot hx h, r.stamped.rank wf (r.fits_slot f X)] at k
  rw [r.stamped.rank wf (r.fits_red f d), red, Lines.colen_redSlot, r.rk_pred]
  have e : (r.slot f X).colen = f.mass * (r.M.bundle X).rank :=
    r.L.colen_slot _ _
  rw [e] at k
  linarith only [k]

omit [r.Fledged] in
theorem wing_upper (hx : r.Fits p x) {w : NNReal} (hw : p.mass ≤ w)
    (d : (duo T).pred X) :
    rk (r.wing x d w) ≤ (w:ℝ)*rk d - x.cost (r.M.cut d) := by
  let v : NNReal := ⟨p.mass, p.mass_nonneg⟩
  have rise := r.wing_rise hx.woven (show v ≤ w from hw) d
  suffices h : rk (r.wing x d v) ≤ (v:ℝ)*rk d - x.cost (r.M.cut d) by linarith only [h,rise]
  have bound : r.wing x d v ≤ r.stamp v (r.red p d) ⊓ r.stamp v x :=
    inf_le_inf_right _ (r.sec_red ..)
  apply (rk_mono bound).trans
  suffices z : gap (r.stamp v (r.red p d)) (r.stamp v x) = x.cost (r.M.cut d) by
    rw [← z, gap, r.stamped.rank (le_refl (v:ℝ)) (r.fits_red p d),
      red, Lines.colen_redSlot, r.rk_pred, r.M.mass_bundle]
    change _ ≤ _ - (_ - p.mass * _ - _)
    have : p.mass = (v : ℝ) := rfl
    rw [this]
    exact le_of_eq (by ring)
  rw [r.gap_stamp (le_refl (v:ℝ)) (r.fits_red p d) hx]
  exact ((r.L.bound_slot _ _).cost_eq hx.le _).symm

omit [r.Fledged] in
theorem wing_charge (hx : r.Fits p x) {z : r.Pan X} (hz : r.Fits f z)
    {w : NNReal} (hp : p.mass ≤ w) (hf : f.mass ≤ w)
    {V} (h : V ≤ r.sec w d) :
    (w:ℝ) * ((duo T).mass X - rk d) - x.colen - (z.colen - z.cost (r.M.cut d)) ≤
      gap (r.stamp w x ⊓ r.stamp w z) V := by
  have m : r.stamp w x ⊓ r.stamp w z ⊓ V ≤ r.wing z d w :=
    le_inf (inf_le_right.trans h) (inf_le_left.trans inf_le_right)
  have b : r.stamp w x ⊔ r.stamp w z ≤ r.stamp w ⊤ := by
    rw [stamp_top]
    exact le_top
  have b' := rk_mono b
  have k := rk_sup_add_rk_inf (r.stamp w x) (r.stamp w z)
  rw [r.stamped.rank hp hx, r.stamped.rank hf hz] at k
  rw [r.stamped.rank hp (r.fits_top _ _), colen_top] at b'
  rw [gap]
  linarith only [(rk_mono m).trans (wing_upper hz hf d), k, b']

omit [r.Fledged] in
theorem sec_upper (d : (duo T).pred X) (w : NNReal) :
    rk (r.sec w d) ≤ (w:ℝ) * rk d := by
  have h := wing_upper (r.fits_top 0 X) (w := w) (by simp) d
  rwa [wing, stamp_top, inf_top_eq, top_cost, sub_zero] at h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
