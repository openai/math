module

public import OAI.NumberTheory.Langlands.Low.Gear
public import OAI.NumberTheory.Langlands.GenericCylinder
public import OAI.NumberTheory.Langlands.TensorPP.OfCategory
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Generic port and window specialization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands
open scoped Ac

section

variable (C : Ac.{0}) [Abel C] [Tensor C] [Measured C] [TensorMeasured C]

/-- The canonical cylinders on a tensor measured category. -/
@[instance_reducible] def bright : Porthole (AF.id C) where
  ten := TensorPP.ofCategory C
  W := 1
  pos := one_pos
  unit := len_tUnit _
  sz {X} s Y := by
    change Sb X at s
    change (len C).sb ((tRight Y).sub s) =
      (len C).sb s * (len C Y / 1)
    rw [div_one]
    change (len C).rk ((tRight Y).map s.incl) = _
    rw [Length.rk_monic _ ((tRight_exact Y).map_monic s.incl_monic)]
    exact len_tObj _ Y

theorem bright_cyl {X} (s : Sb X) (Y : C) :
    (bright C).cyl Y s = s.tensor ⊤ := by
  rw [Sb.tensor_top]
  rfl

end

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {N : Ac.{0}} [Tensor N] (F : TFun N (FB C))

/-- Generic cylinders. -/
@[instance_reducible] def genPort : Porthole (F.toAF.seq (gen C)) :=
  ((bright (FG C)).pull (genT C)).pull F

theorem genPort_cyl {X} (s : Sb (gen C (F X))) (Y : N) :
    (genPort F).cyl Y s =
      ((gen C).map (F.mul X Y).hom).push (s.tensor (⊤ : Sb (gen C (F Y)))) := by
  change (((bright (FG C)).pull (genT C)).pull F).cyl Y s = _
  rw [Porthole.pull_cyl, Porthole.pull_cyl, bright_cyl]
  change Mor.push _ ((aid _).push _) = _
  rw [Mor.aid_push]
  rfl

theorem genPort_rank (X : N) : (genPort F).rank X = rank F X := by
  change len (FG C) (gen C (F X)) / 1 = _
  rw [len_gen, div_one]
  rfl

/-- Specialization from generic port to any positive width. -/
def genSpec {d} (hd : 0 < d) : (genPort F).Spec (port F hd) where
  sp := genRed d
  sp_top := genRed_top _
  sp_bot := genRed_bot _
  inc f p q h := (push_genRed_le d p (F.map f)).trans (genRed_mono d h)
  rk_sp {X} p := by
    change Sb (gen C (F X)) at p
    change rk (genRed d p) / d = rk p / 1
    rw [rk_genRed, max_eq_left hd.le, div_one, mul_div_cancel_left₀ _ hd.ne']
  sp_cyl Y {X} p := by
    change Sb (gen C (F X)) at p
    change genRed d ((genPort F).cyl Y p) = (port F hd).cyl Y (genRed d p)
    rw [port_cyl, genPort_cyl,
      genRed_push (F.mul X Y).hom_isIso.strictMono, genRed_tensor, genRed_top]

end OAI.NumberTheory.Langlands.Low
