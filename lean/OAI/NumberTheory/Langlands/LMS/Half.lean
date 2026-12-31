module

public import OAI.NumberTheory.Langlands.LMS.Data
public import OAI.NumberTheory.Langlands.LMS.Resize.ResizeGaussian
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Square replication and bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS C} {A : Row C}

lemma dyadic_shift_succ (x : S A) (k : ℕ) :
    (⟨_, S.dyadic x (k+1)⟩ : Σ B, S B) = ⟨_, S.dyadic (S.mul x x) k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun a => (⟨_, S.mul a.2 a.2⟩ : Σ B, S B)) ih

namespace Resize

variable {p : S.Section} {c : ℝ} (f : Resize p c T)

lemma map_dyadic (x : S A) (k : ℕ) :
    f (S.dyadic x k) = T.dyadic (f x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (S.mul (S.dyadic x k) _) = T.mul (T.dyadic (f x) k) _
    rw [f.map_mul, ih]

lemma tail₂_apply (x y : S A) {t : ℝ} (ht : 0 ≤ t) :
    tail₂ (f x) (f y) (c * t) = c * tail₂ x y t := by
  have h : f (chop x y t) = chop (f x) (f y) (c * t) := by
    rw [chop, chop, f.map_sup, f.map_inf, f.map_shift, f.map_shift, mul_neg]
  rw [← dist_chop_self _ _ (mul_nonneg f.pos.le ht), ← h,
    f.dist_eq, dist_chop_self _ _ ht]

end Resize

def halfScale : ℝ := (√2)⁻¹


lemma halfScale_pos : 0 < halfScale := by unfold halfScale; positivity

lemma halfScale_sq : halfScale ^ 2 = 1/2 := by
  rw [halfScale, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]

lemma halfScale_succ (a : ℝ) (k : ℕ) :
    halfScale * (a * √(2 ^ (k+1))) = a * √(2 ^ k) := by
  rw [pow_succ, Real.sqrt_mul (by positivity), ← mul_assoc a, halfScale,
    mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

namespace Resize

variable (f : Resize (0 : S.Section) halfScale T)

def repeatSq (x : S A) : T (A * A) := f (S.mul x x)

lemma centered_repeatSq {x : S A} (hx : S.Centered x) :
    T.Centered (f.repeatSq x) :=
  (f.centered_apply _).mpr (hx.mul hx)

lemma repeatSq_zero : f.repeatSq (0 : S A) = 0 := by
  rw [repeatSq, S.mul_zero_zero]
  exact f.map_center _

lemma dist_repeatSq {x y : S A} (hx : S.Centered x) (hy : S.Centered y) :
    dist (f.repeatSq x) (f.repeatSq y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [repeatSq, repeatSq, f.dist_eq, mul_pow, halfScale_sq, hx.dist_mul_sq_left hy]
  ring

lemma fits_repeatSq {g : Gauge} {x : S A} (hx : S.Centered x) (hg : g.Fits x) :
    g.Fits (f.repeatSq x) where
  norm := by
    rw [← f.repeatSq_zero (A := A), f.dist_repeatSq hx (S.centered_zero _)]
    exact hg.norm
  tail ε hε k := by
    rw [repeatSq, ← f.map_dyadic]
    have he (t) : tail₂ (S.dyadic x (k+1)) 0 t =
        tail₂ (S.dyadic (S.mul x x) k) 0 t :=
      congrArg (fun a : Σ B, S B => tail₂ a.2 0 t) (dyadic_shift_succ x k)
    have hz : f (0 : S ((A * A).dyadic k)) = 0 := f.map_center _
    rw [← hz, ← halfScale_succ _ k, ← halfScale_succ ε k,
      f.tail₂_apply _ _ (mul_nonneg (g.cutoff_nonneg _) (by positivity)), ← he]
    exact mul_le_mul_of_nonneg_left (hg.tail ε hε _) halfScale_pos.le

end Resize
end OAI.NumberTheory.Langlands.LMS
