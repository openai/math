module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Fine
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Lantern

/-!
# Costs between rooms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Fine

open CategoryTheory.Langlands


open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

variable [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  [Subsingleton (Eval C)]
  {A B D : FB C} {W h t : ℝ}
  (e : IsoA (A ⊗ₒ B) D) (f : Fine (win W D) h)

-- `hw` explicit in signatures

def left (hw : 0 ≤ W) {y : Sb (win W B)} (hy : AtRate h t y) :
    Fine (win W A) h where
  tax := f.tax * t
  nonneg := mul_nonneg f.nonneg hy.nonneg
  loss x := f.loss (enamel e h x y)
  free := by rw [enamel_bot_left e hw hy.killed]; exact f.free
  gap {x z} hx hz := by
    refine (f.gap (enamel_killed e hw hx hy.killed) (enamel_killed e hw hz hy.killed)).trans ?_
    rw [mul_assoc]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ f.nonneg)
    refine (gap_enamel_left e hw hx hz hy.killed).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hy.le (gap_nonneg ..)
  pair hx hz := by
    rw [enamel_sup_left e hw hx hz hy.killed]
    exact f.pair (enamel_killed e hw hx hy.killed) (enamel_killed e hw hz hy.killed)

def right (hw : 0 ≤ W) {y : Sb (win W A)} (hy : AtRate h t y) :
    Fine (win W B) h where
  tax := f.tax * t
  nonneg := mul_nonneg f.nonneg hy.nonneg
  loss x := f.loss (enamel e h y x)
  free := by rw [enamel_bot_right e hw hy.killed]; exact f.free
  gap {x z} hx hz := by
    refine (f.gap (enamel_killed e hw hy.killed hx) (enamel_killed e hw hy.killed hz)).trans ?_
    rw [mul_assoc]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ f.nonneg)
    refine (gap_enamel_right e hw hy.killed hx hz).trans ?_
    exact mul_le_mul_of_nonneg_right hy.le (gap_nonneg ..)
  pair hx hz := by
    rw [enamel_sup_right e hw hy.killed hx hz]
    exact f.pair (enamel_killed e hw hy.killed hx) (enamel_killed e hw hy.killed hz)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Fine
