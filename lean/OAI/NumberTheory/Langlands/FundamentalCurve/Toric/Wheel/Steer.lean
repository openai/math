module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.CabCut
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove

/-!
# Steering algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {Z : Reg R} {ι : Type} [Fintype ι] [Nonempty ι]
variable [NeutralTensor R]

namespace Wheel
open BS Link
variable (w : Wheel ι Z)

omit [Coherent R] [Nonempty ι] in
lemma spin_eq (x : ι → A.Cut) :
    w.spin x = Finset.univ.sup (fun i => (w.spoke i) ⊗ₓ x i) := rfl

variable (F G : ι → BS A)

lemma steer_const (F : BS A) :
    w.steer (fun _ => F) = (0 : BS Z) ⊗ₛ F := by
  apply BS.ext; ext t; rw [ge_steer, spin_const, ge_left]; rfl

lemma steer_mv (e : Link A B) :
    w.steer (fun i => (F i).mv e) = (w.steer F).mv (e.before Z) := by
  apply BS.ext; ext t
  simp only [ge_steer, ge_mv, spin_eq, turn_finset_sup, turn_before]

lemma steer_add :
    w.steer (fun i => F i + G i) = w.steer F + w.steer G := by
  apply BS.ext
  simp only [steer, add_s]
  rw [← RankHom.mapScore_add]
  refine congrArg _ (Score.coord_ext fun i => ?_)
  simp

lemma steer_scale (r : ℝ) :
    w.steer (fun i => (F i).scale r) = (w.steer F).scale r := by
  apply BS.ext
  simp only [steer, scale_s]
  rw [← RankHom.mapScore_scale]
  refine congrArg _ (Score.coord_ext fun i => ?_)
  simp

lemma steer_mix (r : ℝ) :
    w.steer (fun i => (F i).mix (G i) r) = (w.steer F).mix (w.steer G) r := by
  simp only [mix, steer_add, steer_scale]

lemma steer_ind (x : ι → A.Cut) :
    w.steer (fun i => ind (x i)) = ind (w.spin x) := by
  apply BS.ext
  simp only [steer, ind_s]
  change _ = Score.ind ((w.steering A) x)
  rw [← RankHom.mapScore_ind]
  refine congrArg _ (Score.coord_ext fun i => ?_)
  simp

omit [Coherent R] [Nonempty ι] in
lemma spin_left (x : ι → A.Cut) (y : B.Cut) :
    w.spin (fun i => y ⊗ₓ x i) = (swL B Z A).turn (y ⊗ₓ w.spin x) := by
  simp only [spin_eq, band_finset_sup, turn_finset_sup, turn_swL]

lemma steer_left (B : Reg R) :
    w.steer (fun i => (0 : BS B) ⊗ₛ F i) =
      ((0 : BS B) ⊗ₛ w.steer F).mv (swL ..) := by
  apply BS.ext; ext t
  simp only [ge_steer, ge_left, ge_mv, spin_left]

lemma steer_before (H : BS B) :
    w.steer (fun i => H ⊗ₛ F i) = (H ⊗ₛ w.steer F).mv (swL ..) := by
  conv =>
    lhs
    arg 2
    ext i
    rw [tensor_split]
  rw [steer_add, steer_const, steer_left, tensor_split H (w.steer F), mv_add]
  congr 1
  rw [← mv_swL, tensor_zero_zero]

end Wheel
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
