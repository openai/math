module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Native
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Stamp
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.SceneDefs

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Moving tape predicates into Seat
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  (c : Backdrop T) (A : T.Atlas) [A.Valid] {X : B.R.N}

variable {w : NNReal}

abbrev Vial (w : NNReal) (X : B.R.N) := T.unary.pred (A.tapeWire w ⊗ₒ X)

abbrev nib (v : Vial A w X) : (c.seat A).Ecut (B.R.ofN X) w :=
  OrderDual.toDual v.val

theorem nib_le (x y : Vial A w X) :
    nib c A x ≤ nib c A y ↔ y ≤ x := Iff.rfl

theorem nib_sup (x y : Vial A w X) :
    nib c A (x ⊔ y) = nib c A x ⊓ nib c A y := rfl

theorem nib_inf (x y : Vial A w X) :
    nib c A (x ⊓ y) = nib c A x ⊔ nib c A y := rfl

theorem gap_nib (x y : Vial A w X) :
    gap (nib c A x) (nib c A y) = gap y x := by
  exact gap_toDual _ _

open Arith in
theorem rad_nib {u : NNReal} (l : Nat.Primes) (x : Vial A u X) :
    (c.seat A).rad (B.R.ofN X) l w u (nib c A x) =
      nib c A (T.unary.pre (A.rad l w.prop u.prop ▷ₐ X) x) := by
  let C := B.R.ofN X
  have e : ((A.tape.T w).tensor C).map ((A.tape.T u).tensor C)
      (A.tape.radT l w u ▷ₐ C.obj) = (c.seat A).radixG C l w u := by
    rw [Bundle.map_tensor, Bundle.map_aid]
    rfl
  rw [Seat.rad, ← e]
  rfl

theorem dist_nib (x y : Vial A w X) :
    dist (nib c A x) (nib c A y) = dist x y := rfl

@[simp] theorem nib_top : nib c A (⊤ : Vial A w X) = ⊥ := rfl

@[simp] theorem nib_bot : nib c A (⊥ : Vial A w X) = ⊤ := rfl

theorem val_cyl (x : T.unary.pred X) (Y : B.R.N) :
    (T.unary.ten.cyl Y x).val = (tRight (B.R.ofN Y).gen).sub x.val :=
  B.R.wires_cyl x.val Y

theorem val_lcyl (x : T.unary.pred X) (Y : B.R.N) :
    (T.unary.ten.lcyl Y x).val = (tLeft (B.R.ofN Y).gen).sub x.val :=
  B.R.wires_lcyl Y x.val

omit [B.R.NeutralTensor] in
theorem kernel_puff [LengthComplete B.R.G] (u : ℝ) (p : Profile c.sky.G) :
    (c.seat A).l.kernel u p = A.label.kernel u (inflate c.q p) :=
  A.labelValid.kernel_post A.tapeValid c.q.proj c.q.proj_surjective u p

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]

def tint (w : NNReal) (p : Profile T.K) (X) : Vial A w X :=
  T.unary.ten.cyl X (A.unaryKernel w.prop p)

theorem axis_tint (i : Bool) (w : NNReal) (p : Profile T.K) (X) :
    T.axis i (tint A w p X) = (duo T).ten.cyl X (A.kernel i w.prop p) := by
  rw [tint, (T.axis i).app_cyl, A.kernel_axis]

theorem nib_tint [LengthComplete B.R.G] (w : NNReal) (p : Profile c.sky.G) (X) :
    nib c A (tint A w (inflate c.q p) X) =
      (c.seat A).slot (B.R.ofN X) w p := by
  rw [Seat.slot, kernel_puff, nib,tint, val_cyl]
  rfl

variable [T.ProductLaws]

theorem act_tint (z : T.Z) (w : NNReal) (p : Profile T.K) (X) :
    T.D.action.act z (tint A w p X) = tint A w (p.right z) X := by
  apply (T.axis true).injective
  rw [← T.actAt_axis, axis_tint, axis_tint,
    (T.actAt true z).app_cyl, A.actAt_kernel]

theorem nib_act_tint [LengthComplete B.R.G]
    (z : T.Z) (w : NNReal) (p : Profile c.sky.G) (X) :
    nib c A (T.D.action.act z (tint A w (inflate c.q p) X)) =
      (c.seat A).slot (B.R.ofN X) w (p.right (TimeGroup.map c.q.proj z)) := by
  rw [act_tint, ← inflate_right, nib_tint]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
