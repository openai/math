module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.ShearTest
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Swap
import OAI.NumberTheory.Transcendence.Schanuel.Microstates.FiniteShear

/-!
# Unitary displacement from the lower shear test

The shear bound and the approximation error control displacement on
arbitrary numbers of copies, with a factor of the square root of that number.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

namespace Microstates
open Circuit StateSpace Matrix
open scoped Matrix.Norms.L2Operator

variable (d : Microstates) {n : ℕ} {J : Type} [Fintype J]

open Circuit.BundleLabels in
theorem tensorFamily_addTop (a : J → d.A (Line n)) :
    digitTensorScalars (fun j => d.addTop (a j)) = d.splice rfl (packPi a) (d.hot _) := by
  apply label_injective
  simp only [digitTensorScalars, addTop, splice, hot, label_run, label_packPi, label_pack,
    Finset.prod_mul_distrib]
  have e : d.A.anchor (ComplexDigits n J) d.hi = digitTensorScalars (fun _ => d.hot (ComplexDigits n Unit)) := by
    rw [digitTensorScalars]
    unfold hot
    rw [← anchor_pi, run_anchor]
  rw [e, digitTensorScalars, label_run, label_packPi]
  rfl

variable [DecidableEq J]

private theorem short {g : Matrix J J ℂ} (hg : InversePair g gᴴ) : ‖g‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose, hg.left, one_pow]
  exact l2_opNorm_one_le

variable [Facts] [Ready] [GLAction] {d} {a : d.A (Line n)} {B : ℝ}

private theorem shearDist_tensorFamily_le (ht : d.Tests a B) (hc : d.Capped a) (x : d.Pad Unit)
    {g : Matrix J J ℂ} (hg : InversePair g gᴴ) :
    let y := d.tensorScalars fun _ : J => x
    d.shearDist g y y ≤
      (B + 132 * (d.hi - d.lo) + 4 * dist x.val (d.embed (d.addTop a))) * √(Nat.card J) := by
  intro y
  let b := digitTensorScalars fun _ : J => d.addTop a
  have e : dist y.val (d.embed b) =
      dist x.val (d.embed (d.addTop a)) * √(Nat.card J) := by
    rw [dist_comm, dist_comm x.val,
      ← sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))]
    simp only [y, b, sq_embed_tensorScalars, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.card_eq_fintype_card]
    exact mul_comm ..
  have hg' : InversePair gᵀ gᵀᴴ := hg.transpose
  let z := packPi fun _ : J => a
  have hz : d.Capped z := (caps_packPi ..).mpr ⟨d.ok, fun _ => hc⟩
  refine (d.shearDist_le g y y (a := b) (b := b)
    (C := B * √(Nat.card J) + 132 * (d.hi - d.lo) * √(Nat.card J)) ?_).trans_eq (by rw [e]; ring)
  filter_upwards [eventually_large n] with m hm
  dsimp only [b]
  rw [tensorFamily_addTop, grow_half d hm]
  exact (FiniteShear.bound d _ (short hg') _ hz.lower hz).trans
    (add_le_add (ht J _ hg') le_rfl)

theorem Tests.dist_tensorFamily (ht : d.Tests a B) (hc : d.Capped a) (x : d.Pad Unit)
    {g : Matrix J J ℂ} (hg : InversePair g gᴴ) :
    let y := d.tensorScalars fun _ : J => x
    dist (d.gl g y) y ≤
      3 * (B + 132 * (d.hi - d.lo) + 4 * dist x.val (d.embed (d.addTop a))) *
        √(Nat.card J) := by
  intro y
  have h : InversePair gᴴ gᴴᴴ := by rw [conjTranspose_conjTranspose]; exact hg.symm
  refine (d.dist_gl_le_shearDist hg y y).trans ?_
  linear_combination 2 * shearDist_tensorFamily_le ht hc x hg + shearDist_tensorFamily_le ht hc x h

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
