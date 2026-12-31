module

public import OAI.NumberTheory.Langlands.SbScoreCoherence
public import OAI.NumberTheory.Langlands.Measured.Measured
public import OAI.NumberTheory.Langlands.Row.RowDim
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.Weight.BTWeight
public import OAI.NumberTheory.Langlands.Score2.ScoreBT
public import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Generic system of subobject flags

For a measured tensor category complete in length. Probability units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

variable {C : Ac} [Abel C] [Tensor C] [Rows C] [Measured C]

/-- Compatibility of `Rows` dimension and length. -/
class RowsLength (C : Ac) [Abel C] [Tensor C] [Rows C] [Measured C] : Prop where
  len_eq (A : Row C) : len C A.obj = A.dim

section
attribute [local instance] Measured.rows

instance {D : Ac} [Abel D] [Tensor D] [Measured D] [TensorMeasured D] :
    RowsLength D where
  len_eq _ := rfl

end

variable [LengthComplete C]

namespace Flags

variable {A B : Row C}

abbrev Pt (A : Row C) := Weight A.dimPos⁻¹ (Score2 (Sb A.obj))

def act (e : A.Iso B) (x : Pt A) : Pt B :=
  ⟨e.toIsoA.rankHom.mapScore2 x.val⟩

def sum (h : A.Same B) (x : Pt A) (y : Pt B) : Pt h.sum :=
  ⟨x.val.prod y.val⟩

def mul [TensorMeasured C] (x : Pt A) (y : Pt B) : Pt (A * B) :=
  ⟨x.val.tensor y.val⟩

theorem ext {x y : Pt A} (e : x.val.toScore = y.val.toScore) : x = y :=
  Weight.ext (Score2.toScore_injective e)

theorem dim_rk (x : Pt A) : A.dim * rk x = x.val.mean :=
  mul_inv_cancel_left₀ A.dim_ne_zero _

theorem dim_dist_sq (x y : Pt A) : A.dim * dist x y ^ 2 = dist x.val y.val ^ 2 := by
  rw [Weight.dist_sq]
  exact mul_inv_cancel_left₀ A.dim_ne_zero _

theorem rk_act (e : A.Iso B) (x : Pt A) : rk (act e x) = rk x := by
  apply mul_left_cancel₀ B.dim_ne_zero
  rw [dim_rk, ← e.dim_eq, dim_rk]
  exact e.toIsoA.mean_score _

theorem rk_sum (h : A.Same B) (x : Pt A) (y : Pt B) :
    h.sum.dim * rk (sum h x y) = A.dim * rk x + B.dim * rk y := by
  rw [dim_rk, dim_rk, dim_rk]
  exact x.val.mean_prod _

theorem gap_shear (x y : Pt A) :
    2 * gap (act (.shear (.refl A) (aid _)) (sum .rfl x y)) (sum .rfl x y) = gap x y := by
  have e : act (.shear (.refl A) (aid _)) (sum .rfl x y) ⊓ sum .rfl x y =
      sum .rfl (x ⊓ y) y := ext (x.val.toScore.shear_prod_inf y.val)
  apply mul_left_cancel₀ A.dim_ne_zero
  have ed : A.dim * 2 = (Row.Same.refl A).sum.dim := by rw [Row.dim_sum, mul_two]
  rw [← mul_assoc, ed, gap, rk_act, e, mul_sub, rk_sum, rk_sum, gap]
  ring

theorem rk_zero (A : Row C) : rk (0 : Pt A) = 0 := by
  apply mul_left_cancel₀ A.dim_ne_zero
  rw [dim_rk, mul_zero]
  exact Score.mean_zero

theorem mass [RowsLength C] (A : Row C) : BT.mass (Pt A) = 1 := by
  change A.dim⁻¹ * rk (⊤ : Sb A.obj) = 1
  rw [Sb.rk_top, RowsLength.len_eq, inv_mul_cancel₀ A.dim_ne_zero]

variable [TensorMeasured C] [RowsLength C]

theorem rk_mul (x : Pt A) (y : Pt B) : rk (mul x y) = rk x + rk y := by
  apply mul_left_cancel₀ (A * B).dim_ne_zero
  rw [dim_rk, Row.dim_mul]
  change (x.val.tensor y.val).mean = _
  rw [Score2.mean_tensor, RowsLength.len_eq, RowsLength.len_eq, ← dim_rk, ← dim_rk]
  ring

theorem dist_mul_sq (x : Pt A) (y : Pt B) :
    dist (mul x y) 0 ^ 2 = dist x 0 ^ 2 + dist y 0 ^ 2 + 2 * (rk x * rk y) := by
  apply mul_left_cancel₀ (A * B).dim_ne_zero
  rw [dim_dist_sq, Row.dim_mul]
  change dist (x.val.tensor y.val) 0 ^ 2 = _
  have hx := dim_dist_sq x 0
  have hy := dim_dist_sq y 0
  rw [Weight.val_zero] at hx hy
  rw [Score2.norm_tensor_sq, RowsLength.len_eq, RowsLength.len_eq,
    ← hx, ← hy, ← dim_rk, ← dim_rk]
  ring

end Flags

variable [TensorMeasured C] [RowsLength C]
variable (C)

/-- System of flags. When using canonical rows, install
`letI := Measured.rows C` or make it a local instance. -/
def flags : LMS C where
  Pt := Flags.Pt
  complete _ _ := inferInstance
  cat _ _ := inferInstance
  mass := Flags.mass
  rk_zero := Flags.rk_zero
  act := Flags.act
  sum := Flags.sum
  mul := Flags.mul
  act_refl x := Flags.ext (IsoA.refl_score x.val.toScore)
  act_trans e f x := Flags.ext (e.toIsoA.trans_score x.val.toScore f.toIsoA)
  act_zero e := Flags.ext e.toIsoA.rankHom.mapScore_zero
  act_sum e f _ x y := Flags.ext (Score.ext (funext fun t =>
    Sb.push_map_prod (x.val.ge t) (y.val.ge t) e.hom f.hom))
  act_sumAssoc _ _ x y z := Flags.ext (Score.ext (funext fun t =>
    Sb.push_assoc_prod (x.val.ge t) (y.val.ge t) (z.val.ge t)))
  act_sumComm _ x y := Flags.ext (Score.ext (funext fun t =>
    Sb.push_swap_prod (x.val.ge t) (y.val.ge t)))
  sum_zero_zero _ := Flags.ext Score.prod_zero
  act_mul e f x y := Flags.ext (Score.tensor_nat x.val.toScore y.val.toScore e.toIsoA f.toIsoA)
  act_mulAssoc x y z := Flags.ext (Score.tensor_assoc x.val.toScore y.val.toScore z.val.toScore)
  act_mulComm x y := Flags.ext (Score.tensor_comm x.val.toScore y.val.toScore)
  act_oneMul x := Flags.ext (Score.tensor_lunit x.val.toScore)
  act_mulOne x := Flags.ext (Score.tensor_runit x.val.toScore)
  act_sumMul _ x y z := Flags.ext (Score.prod_tensor x.val.toScore y.val.toScore z.val.toScore)
  act_mulSum _ x y z := Flags.ext (Score.tensor_prod x.val.toScore y.val.toScore z.val.toScore)
  mul_zero_zero A B := Flags.ext
    (((Sb.pair A.obj B.obj).tensor_zero 0).trans (RankHom.mapScore_zero _))
  rk_act := Flags.rk_act
  act_shift e x t := Flags.ext (e.toIsoA.rankHom.mapScore_addConst x.val.toScore t)
  act_mono e _ _ h := e.toIsoA.rankHom.mapScore2_mono h
  rk_sum := Flags.rk_sum
  sum_shift _ x y t := Flags.ext (Score.prod_addConst x.val.toScore y.val.toScore t)
  sum_sup _ x x' y y' := Flags.ext
    (Score.prod_sup x.val.toScore x'.val.toScore y.val.toScore y'.val.toScore)
  rk_mul := Flags.rk_mul
  shift_mul {A B} x y t := Flags.ext
    ((Sb.pair A.obj B.obj).tensor_addConst_left x.val.toScore y.val.toScore t)
  mul_sup_left {A B} x x' y := Flags.ext
    ((Sb.pair A.obj B.obj).tensor_sup_left x.val.toScore y.val.toScore x'.val.toScore)
  sum_interval {_ _} _ {x x' y z} h h' := by
    obtain ⟨s, e⟩ := Score2.prod_interval (F := x.val) (F' := x'.val)
      (G := y.val) (H := z.val) h h'
    exact ⟨⟨s⟩, Weight.ext e.symm⟩
  gap_shear := Flags.gap_shear

instance : (flags C).Cone where
  btc A := inferInstanceAs (BTCone (Flags.Pt A))

instance : (flags C).Pure where
  centered {A} x h := by
    change Flags.Pt A at x
    change dist (Flags.mul x x) 0 ^ 2 = 2 * dist x 0 ^ 2
    change rk (show Flags.Pt A from x) = 0 at h
    rw [Flags.dist_mul_sq, h]
    ring

end OAI.NumberTheory.Langlands.LMS
