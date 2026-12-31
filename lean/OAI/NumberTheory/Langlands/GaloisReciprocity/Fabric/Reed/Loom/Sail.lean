module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Warp
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Vane
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Positive envelopes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (x : L.Cut X i)

/-- The fixed width cost in the crossing orientation. -/
abbrev tax (X : Shape c.sky) {Z} (p : (duo T).pred Z) :=
  -T.d (L.r X.side).y p

abbrev wear := (L.facet X.side.flip x).colen

abbrev drape (w : NNReal) := L.dye X.side.flip x w

abbrev sail (w : NNReal) :=
  (L.r X.side).vane (L.r X.side.flip) (L.facet X.side.flip x) w

theorem wear_le : L.wear x ≤ X.otherMass := by
  rw [wear, colen_facet]
  exact X.side.flip.mass_mono (L.law.occ_le x)

variable (w : NNReal)

theorem rk_drape (hw : X.otherMass ≤ w) :
    rk (L.drape x w) = w - L.wear x :=
  L.rk_dye _ x hw

theorem read_drape (hw : X.otherMass < w) :
    L.Marked X.side.flip w (L.drape x w) ((L.deck X.side.flip).read x w) :=
  L.read_dye _ x hw

theorem tax_drape (h : X.Regular) (hw : X.otherMass < w) :
    L.tax X (L.drape x w) = L.base.xi x + ↑((w:ℝ)*(X.mass*rk x)) := by
  have a := (L.read_drape x w hw).height
  have k : (X.side.flip.form X.thick).mass < w := by rw [Side.mass_form]; exact hw
  rw [swap_x] at a
  have g := (L.good _).ht_read h k x
  rw [Side.flip_flip, ← L.law.len_eq] at g
  exact a.symm.trans g

theorem tax_le (h : X.Regular) (hw : X.otherMass < w)
    {ε : ℝ} (he : L.base.fuel x ≤ ε) :
    L.tax X (L.drape x w) ≤ ↑(ε + (w*(X.mass*rk x)-X.mass*L.wear x) : ℝ) := by
  rw [L.tax_drape x w h hw,Surface.xi,EReal.coe_add]
  refine le_trans ?_ (add_le_add he le_rfl)
  rw [Surface.fuel,sub_eq_add_neg,add_assoc,add_assoc,← EReal.coe_neg,
    ← EReal.coe_add,← EReal.coe_add]
  apply add_le_add le_rfl
  rw [EReal.coe_le_coe_iff]
  linarith only [mul_le_mul_of_nonneg_left (L.wear_le x) X.mass_nonneg,
    mul_nonneg X.otherMass_nonneg (L.base.len_nonneg x)]

theorem tax_simple (h : X.Regular) (hw : X.otherMass < w)
    {ε : ℝ} (he : L.base.fuel x ≤ ε) :
    L.tax X (L.drape x w) ≤ ↑(ε + w*X.mass : ℝ) := by
  refine (L.tax_le x w h hw he).trans (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl ?_))
  refine (sub_le_self _ (mul_nonneg X.mass_nonneg (L.facet _ _).colen_nonneg)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg w.prop X.mass_nonneg) (Rack.rk_le_one _ _)

theorem sail_le (t : ℝ) : L.sail x w t ≤ L.drape x w :=
  vane_le ..

theorem tax_sail {t : ℝ} (ht : 0 ≤ t) :
    L.tax X (L.sail x w t) ≤ L.tax X (L.drape x w) :=
  vane_cost_le _ _ _ _ ht

theorem sail_cover (hw : 0 < (w:ℝ)) (t : ℝ) :
    L.sail x w t ≤ (L.r X.side.flip).sec w (L.answer x t) :=
  (L.r X.side).vane_cover (L.r X.side.flip) (L.ne _).symm (L.pair _ x) hw (L.win_flash x t)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
