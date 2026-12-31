module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.FacetPlay

/-!
# Binary blending of panel modifications
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

abbrev Pan (i : Alphabet) := (L.r s).Pan (b.spark i)

def blend (x : L.Pan s i) (y : L.Pan s j) : L.Pan s (i.prod j) :=
  (L.r s).M.panIso (b.joiner i j) ((L.r s).M.tenPan x y)

variable {s}

theorem blend_mono {x x' : L.Pan s i} {y y' : L.Pan s j} (hx : x ≤ x') (hy : y ≤ y') :
    L.blend s x y ≤ L.blend s x' y' :=
  OrderIso.monotone _ ((L.r s).M.tenPan_mono hx hy)

theorem blend_sup (x : L.Pan s i) (y z : L.Pan s j) :
    L.blend s x (y ⊔ z) = L.blend s x y ⊔ L.blend s x z := by
  unfold blend
  rw [((L.r s).M.tenPan_left ..).sup, map_sup]

theorem sup_blend (x y : L.Pan s i) (z : L.Pan s j) :
    L.blend s (x ⊔ y) z = L.blend s x z ⊔ L.blend s y z := by
  unfold blend
  rw [((L.r s).M.tenPan_right ..).sup, map_sup]

theorem colen_blend (x : L.Pan s i) (y : L.Pan s j) :
    (L.blend s x y).colen = x.colen + y.colen := by
  rw [blend, (L.r s).M.colen_panIso, (L.r s).M.colen_tenPan]
  rw [mass_spark, mass_spark, one_mul, mul_one, add_comm]

open Arith Bundle Panel
variable (s)

abbrev depth (p : Profile c.sky.G) (i) : L.Pan s i := (L.r s).letter c (s.form p) _

theorem blend_depth (p q : Profile c.sky.G) :
    L.blend s (L.depth s p i) (L.depth s q j) = L.depth s (p + q) (i.prod j) := by
  have h (u v : Profile T.K) :
      (L.r s).L.curtain (u + v) = (L.r s).L.curtain u + (L.r s).L.curtain v := by
    apply Curtain.ext
    apply Twist.ext
    exact Lines.negative_add ..
  unfold depth letter slot Lines.slot blend
  rw [Side.form_add, inflate_add, WireSys.ArithModel.tenPan,
    Curtain.panel_tensor_panel, move_curtain, (L.r s).M.panIso_panel, h]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
