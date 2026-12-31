module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Cashier
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel
import OAI.NumberTheory.Langlands.DoorPay
import OAI.NumberTheory.Langlands.Low.Door.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open scoped Ac WindowOp
open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Dust

set_option autoImplicit false

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {d : Podium B} (t : Issuer d) (b : d.R.Back)

local notation "J" => d.speaker b

variable {X Y : B.N.op} {Z : FB d.R.C.op}

omit [GenericKit] [Wires.ExtensionKit] in
private lemma leg_seq {M N : Ac} (F : AF M N)
    {A C : N} {X Y Z : M} {a : Mor A (F X)} {b : Mor C (F Y)}
    {g : Mor A C} {f : Mor X Y}
    (h : g ≫ₐ b = a ≫ₐ F.map f) (k : Mor Y Z) :
    a ≫ₐ F.map (f ≫ₐ k) = g ≫ₐ b ≫ₐ F.map k := by
  rw [AF.map_seq, ← Mor.seq_assoc, ← h, Mor.seq_assoc]

private def coupon (f : Mor Z (J (d.wire X))) :
    Mor (d.cast X.unop) (FB.unflip Z.op) :=
  ((d.echo b zero_lt_one).app X.unop).inv ≫ₐ FB.unflip.map f.op

omit [GenericKit] in
private theorem win_coupon (w : ℝ) (f : Mor Z (J (d.wire X))) :
    (win w).map (coupon b f) = ((win w).map f).unop := by
  have e : (win w).map ((d.echo b zero_lt_one).app X.unop).inv = aid (win w (d.cast X.unop)) :=
    eq_of_heq (byEq_inv (d.echoes b zero_lt_one) X.unop (win w))
  rw [coupon, AF.map_seq, e]
  exact Mor.aid_seq _

omit [GenericKit] in
private theorem coupon_seq (f : Mor Z (J (d.wire X))) (k : Mor X Y) :
    coupon b (f ≫ₐ (J).map (d.wire.map k)) = d.cast.map k.unop ≫ₐ coupon b f := by
  let F := (FB.unflip (C := d.R.C)).toAF
  let a : Mor (d.cast Y.unop) (F (J (d.wire Y)).op) := ((d.echo b zero_lt_one).app Y.unop).inv
  let c : Mor (d.cast X.unop) (F (J (d.wire X)).op) := ((d.echo b zero_lt_one).app X.unop).inv
  exact leg_seq F (f := ((J).map (d.wire.map k)).op)
    (a := a) (b := c) (g := d.cast.map k.unop)
    ((d.echo b zero_lt_one).symm.natural k.unop) f.op

private theorem fits (a : t.sys.op.pred X) (f : Mor Z (J (d.wire X))) :
    (∀ w, ((win w).map f).range ≤ cash t b a w) ↔
      t.bullet.onto X.unop a ≤ ((gen d.R.C).map (coupon b f)).ker := by
  change _ ↔ Mor.Sends _ _ ⊥
  rw [gen_sends_iff]
  apply forall_congr'
  intro w
  erw [← Sb.unop_le_unop, cash, Sb.unop_op, Sb.unop_range, win_coupon, genRed_bot]
  rfl

/-- All windows of the column f hit `cash (pre k a)` iff all windows of the composite
hit `cash a`. No assertion that the window **pullback** equals `cash (pre k a)`! -/
theorem cash_pre (a : t.sys.op.pred Y) (f : Mor Z (J (d.wire X))) (k : Mor X Y) :
    (∀ w, ((win w).map f).range ≤ cash t b (t.sys.op.pre k a) w) ↔
    (∀ w, ((win w).map (f ≫ₐ (J).map (d.wire.map k))).range ≤ cash t b a w) := by
  rw [fits, fits, coupon_seq, AF.map_seq, Mor.ker_seq, ← Mor.push_le_iff]
  exact iff_of_eq (congrArg (· ≤ _) (t.bullet.showIn.app_map k.unop a))

theorem cashPairs : CashPairs t b := by
  intro X a v
  have k := t.widen_special (X := X.unop) v a
  exact (congrArg _ k).mpr ((d.gate_pair b v.prop ..).mpr (t.pair (X := X.unop) v.prop a))

theorem cash_ker {V : d.armor.B.N} (f : Mor (d.wire X) V) (a : t.sys.op.pred X)
    (h : ∀ v, (d.port v).tag ((d.armor.eye v).eval.map f).ker =
      (t.tailor.special v).sp a) (w : ℝ) :
    ((win w).map ((J).map f)).ker = cash t b a w := by
  rcases le_or_gt w 0 with k|k
  · apply Sb.ext; intro x; rw [el_win_of_nonpos _ k x]; simp
  · let v : Size := ⟨w,k⟩
    exact ((d.pair_kernel b k f).eq (cashPairs t b a v)).mp
      ((d.widen_ker v f).symm.trans (congrArg (d.widen v) (h v)))

attribute [local instance] Podium.minusQ

theorem showCut_cash (a : t.sys.op.pred X) (u v : Size) :
    (d.pay b u v).holder.showCut (cash t b a v) = (t.tailor.special v).sp a :=
  ((d.gate b).pay_showCut u v (cashPairs t b a v)).trans
    ((d.A.op.widen v).symm_sb _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
