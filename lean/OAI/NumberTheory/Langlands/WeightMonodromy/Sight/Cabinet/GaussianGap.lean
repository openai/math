module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cabinet.CabinetBeam
public import OAI.NumberTheory.Langlands.Rack.Ark.ArkFlow
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Equal calls for passive rays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

namespace Cabinet

open Geometry.Langlands

open ArithmeticGeometry.Langlands.Adic EN ProbabilityTheory MeasureTheory

variable [Env] [ProbeAPI] {Ω : Type} [Finite Ω] [Nonempty Ω] {p : ℕ} [Fact p.Prime] {ρ : ℝ}
  (C : Cabinet Ω p ρ)
variable {d : Drift p} (k : Probe Ω d) (x y : d.T.X)

lemma path_law {t : ℝ} (ht : 0 ≤ t) :
    displacement 0 (C.path k x t) =
      gaussianReal 0 ((t * √(ρ * logCard k.T))^2).toNNReal := by
  have h : dist (C.path k x t) 0 = _ := (C.normal k x ht).tight
  have d := C.dist_path k x ht le_rfl
  rw [path_zero, sub_zero, abs_of_nonneg ht, h] at d
  rw [← d]
  exact (C.normal k x ht).gaussian

lemma gap_path {t η : ℝ} (ht : 0 ≤ t) (he : 0 ≤ η) (a : ℝ) :
    gap (shift 0 (η*a)) (C.path k y (η*t)) = η * gap (shift 0 a) (C.path k x t) := by
  have h : displacement 0 (C.path k y (η*t)) =
      (displacement 0 (C.path k x t)).map (η * ·) := by
    rw [C.path_law k y (mul_nonneg he ht), C.path_law k x ht,
      gaussianReal_map_const_mul, mul_zero, mul_assoc, mul_pow,
      Real.toNNReal_mul (sq_nonneg _)]
    rw [show (η^2).toNNReal = ⟨_, sq_nonneg η⟩ from
      Subtype.ext (Real.coe_toNNReal _ (sq_nonneg _))]
    rfl
  rw [← integral_max_sub_displacement, ← integral_max_sub_displacement, h,
    integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by
    dsimp only
    rw [mul_max_of_nonneg _ _ he, mul_sub, mul_zero])

lemma gap_shift_path {t η : ℝ} (ht : 0 ≤ t) (he : 0 ≤ η) (a b : ℝ) :
    gap (shift 0 (η*a)) (shift (C.path k y (η*t)) (η*b)) =
      η * gap (shift 0 a) (shift (C.path k x t) b) := by
  simp only [gap_shift_right, shift_shift]
  rw [← mul_neg, ← mul_add, gap_path C k x y ht he]

variable {X : Type} [Lattice X] [Ranked X] [BT X] [RankCC X]
variable {η : ℝ} {B : Shares.{0}}

/-- Carry injected key cuts, assuming transfer of the injected ray points. -/
theorem carry
    (j : C.X → X) {o : X} (ho : j 0 = o)
    (f : (w : PosReal) → C.sys.win w → BTWin o w)
    (hf : ∀ w z, f w (BTWin.clip 0 w z) = BTWin.clip o w (j z))
    (hs : ∀ z a, j (shift z a) = shift (j z) a)
    (D : ℝ) (hg : ∀ z z', gap (j z) (j z') = D * gap z z')
    (T : Rack.Ark X B η) {w v : PosReal} (hv : v.val = η * w.val)
    {t : ℝ} (ht : 0 ≤ t) (xs : B → d.T.X) (y : d.T.X)
    (h : T.map (fun i => j (C.path k (xs i) (t*w))) o = j (C.path k y (t*v)))
    (s : ℝ) :
    (T.flow o hv).map (B.vec fun i => f w (C.bank.cut k (xs i) w t s)) =
      f v (C.bank.cut k y v t s) := by
  let b := w.val / 2 - s * w
  let u (i : B) := shift (C.path k (xs i) (t*w)) b
  let z := shift (C.path k y (t*v)) (η*b)
  have matchGap (a : ℝ) :
      gap (shift o (η*a)) (j z) = η * B.avg (fun i => gap (shift o a) (j (u i))) := by
    rw [← Rack.Ark.avg_mul_left]
    have step (i : B) : η * gap (shift o a) (j (u i)) = gap (shift o (η*a)) (j z) := by
      dsimp only [u, z]
      rw [← ho, ← hs, ← hs, hg, hg, hv, mul_left_comm t,
        C.gap_shift_path k (xs i) y (mul_nonneg ht w.property.le) T.pos.le]
      ring
    simp_rw [step, Shares.avg_const, T.total, one_mul]
  have coeff : v.val / 2 - s * v.val = η*b := by dsimp only [b]; rw [hv]; ring
  change (T.flow o hv).map (B.vec fun i => f w (BTWin.clip 0 w (u i))) =
    f v (BTWin.clip 0 v (shift _ (v.val / 2 - s * v.val)))
  simp_rw [hf, coeff]
  refine T.carries_clip o hv (fun i => j (u i)) (j z) ?_ ?_ ?_
  · dsimp only [u, z]
    simp_rw [hs, T.shift_outer, h]
  · simpa only [mul_zero, shift_zero] using matchGap 0
  · rw [hv]; exact matchGap w

end Cabinet
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
