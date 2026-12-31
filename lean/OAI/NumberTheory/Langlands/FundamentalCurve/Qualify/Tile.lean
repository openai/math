module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.NC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Gap
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Cell cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open Combinatorics.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor]
variable (A C : R.N)

theorem wl_scales : ScalesGap (R.ofN C).rank (wl A C) := by
  have := (Pad.right A C).scales
  have eq : (Pad.right A C).pad = wl A C := funext (Pad.right_pad _ _)
  rw [eq] at this
  exact this

theorem wr_scales : ScalesGap (R.ofN A).rank (wr A C) := by
  have := (Pad.left A C).scales
  have eq : (Pad.left A C).pad = wr A C := funext (Pad.left_pad _ _)
  rw [eq] at this
  exact this

theorem wl_top : wl A C ⊤ = ⊤ := AF.sub_top ..
theorem wl_bot : wl A C ⊥ = ⊥ := AF.sub_bot ..
theorem wr_top : wr A C ⊤ = ⊤ := AF.sub_top ..
theorem wr_bot : wr A C ⊥ = ⊥ := AF.sub_bot ..

theorem tile_eq (X : NC A) (Y : NC C) :
    tile A C X Y = X.tensor Y :=
  (Sb.tensor_eq_inf ..).symm

theorem tile_rank (X : NC A) (Y : NC C) :
    rk (tile A C X Y) = rk X * rk Y := by
  rw [tile_eq]
  exact Sb.rk_tensor ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
