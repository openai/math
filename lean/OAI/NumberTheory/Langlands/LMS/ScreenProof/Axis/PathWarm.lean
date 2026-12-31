module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis
public import OAI.NumberTheory.Langlands.LMS.Test
public import OAI.NumberTheory.Langlands.RayDefs
public import OAI.NumberTheory.Langlands.Preserves
import OAI.NumberTheory.Langlands.CAT0Line
import OAI.NumberTheory.Langlands.IsGeoLine.ParallelTest
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.TestGeometry

/-!
# Sending points to the rebased heads

Each point gives a whole longitudinal line there, all parallel to the rebased axis.
The actual construction comes later (ultralimit).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof

open EN Rack _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
  {S : Stage C n}

namespace Axis

def heat (D : Axis S) (p) {A} (x : S.sys p A) (t : ℝ) :=
  (S.sun p).flow (D A) x t

structure Warm (D : Axis S) where
  L (p : RefSite I) : LMS C
  w (p) {A} : S.sys p A → ℝ → L p A
  dist_w (p) {A} (x y : S.sys p A) (a b : ℝ) :
    Tendsto (fun t => dist (D.heat p x (t+a)) (D.heat p y (t+b))) atTop
      (𝓝 (dist (w p x a) (w p y b)))
  zero (p) (A) : w p (0 : S.sys p A) 0 = 0
  shift_eq (p) {A} (x : S.sys p A) (a c) : w p (shift x c) a = shift (w p x a) c
  act (p) {A B} (e : Row.Iso A B) (x : S.sys p A) (a) :
    w p ((S.sys p).act e x) a = (L p).act e (w p x a)
  mul (p) {A B} (x : S.sys p A) (y : S.sys p B) (a) :
    w p ((S.sys p).mul x y) a = (L p).mul (w p x a) (w p y a)
  sum (p) {A B} (h : Row.Same A B) (x : S.sys p A) (y : S.sys p B) (a) :
    w p ((S.sys p).sum h x y) a = (L p).sum h (w p x a) (w p y a)
  centered (p) {A} {x : S.sys p A} (hx : (S.sys p).Centered x) (a) : (L p).Centered (w p x a)
  pure : (L .gen).Pure
  jensen (p) {Ω : Type} [TopologicalSpace Ω] {J : JensenTest Ω}
      (hJ : J.Regular) {g : Gens (S.sys p) Ω} (hg : Sound J (S.sys p) g) :
    ∃ g', Sound J (L p) g' ∧
      ∀ {A} {x : Ω → S.sys p A}, x ∈ g A →
        (∀ t, 0 ≤ t → (fun s => D.heat p (x s) t) ∈ g A) →
        (fun s => w p (x s) 0) ∈ g' A

namespace Warm

variable {D : Axis S} (W : D.Warm) (p : RefSite I) {A : Row C}

lemma test (m : Test A) :
    W.w p (m.eval (S.sys p)) 0 = m.eval (W.L p) := by
  induction m <;> simp_all only [Test.eval, W.zero, W.shift_eq, W.act, W.sum]

def path (A) := W.w p (0 : S.sys p A)

lemma path_zero (A) : W.path p A 0 = 0 := W.zero p A

lemma path_act {B} (e : A.Iso B) (t) : (W.L p).act e (W.path p A t) = W.path p B t := by
  rw [path, path, ← W.act, LMS.act_zero]

lemma path_mul (A B) (t) :
    W.path p (A*B) t = (W.L p).mul (W.path p A t) (W.path p B t) := by
  rw [path, path, path, ← W.mul, LMS.mul_zero_zero]

lemma path_sum {B} (h : A.Same B) (t) :
    W.path p h.sum t = (W.L p).sum h (W.path p A t) (W.path p B t) := by
  rw [path, path, path, ← W.sum, LMS.sum_zero_zero]

lemma path_centered (A) (t) : (W.L p).Centered (W.path p A t) :=
  W.centered p (LMS.centered_zero ..) t

lemma heat (x : S.sys p A) (a) {t} (ht : 0 ≤ t) :
    W.w p (D.heat p x t) a = W.w p x (t+a) := by
  refine dist_eq_zero.mp (tendsto_nhds_unique (W.dist_w ..) (tendsto_const_nhds.congr' ?_))
  filter_upwards [eventually_ge_atTop (-a)] with r hr
  unfold Axis.heat Solar.flow
  rw [Tits.ray_ray _ _ ht (by linarith), show t + (r+a) = r+(t+a) by ring, dist_self]

lemma bound (x : S.sys p A) (t) :
    dist (W.w p x t) (W.path p A t) ≤ dist x 0 :=
  le_of_tendsto' (W.dist_w ..) fun _ => Tits.ray_dist_le ..

variable [JTheory.{0}]

lemma dist_line (x : S.sys p A) (s t) :
    dist (W.w p x s) (W.w p x t) = |s-t| * dist (D A) 0 := by
  refine tendsto_nhds_unique (W.dist_w ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (-s), eventually_ge_atTop (-t)] with r hs ht
  unfold Axis.heat Solar.flow
  rw [Tits.dist_ray _ _ (by linarith) (by linarith), add_sub_add_left_eq_sub,
    (S.sun p).laws.dir_norm]

lemma line (x : S.sys p A) : IsGeoLine (W.w p x) :=
  IsGeoLine.of_dist _ (W.dist_line p x)

lemma axis (A) : IsGeoLine (W.path p A) := W.line p 0

omit [JTheory] in
lemma same_end {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] {f g : ℝ → X}
    (hf : IsGeoRay f) (hg : IsGeoRay g)
    {K : ℝ} (bound : ∀ t, 0 ≤ t → dist (f t) (g t) ≤ K) :
    titsEnd f = titsEnd g := by
  apply Tits.unique_asymptotic (f 0) (g 0)
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop (a := K) tendsto_id)
  · filter_upwards [eventually_ge_atTop 0] with t ht using div_nonneg dist_nonneg ht
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hf.titsEnd_ray ht, hg.titsEnd_ray ht]
    exact div_le_div_of_nonneg_right (bound t ht) ht

lemma shift_line (x : S.sys p A) (a t) :
    slide (W.path p A) (W.w p x a) t = W.w p x (a+t) := by
  have h := same_end (W.line p x).ray (W.axis p A).ray (fun t _ => W.bound p x t)
  have k : titsBack (W.w p x) = titsBack (W.path p A) :=
    same_end (W.line p x).rev.ray (W.axis p A).rev.ray (fun t _ => W.bound p x (-t))
  unfold slide
  rw [← h, ← k]
  exact (W.line p x).slide_line a t

lemma parallel (x : S.sys p A) (a) : GeoParallel (W.path p A) (W.w p x a) := by
  rw [(W.axis p A).parallel_iff zero_lt_one, W.shift_line, W.shift_line, add_neg_cancel_right]

lemma parallel_dist (x : S.sys p A) (a t) :
    dist (W.w p x a) (W.path p A t)^2 + dist (W.w p x a) (W.path p A (-t))^2 =
      2 * dist (W.w p x a) 0 ^ 2 + 2 * t^2 * dist (W.path p A 1) 0 ^ 2 := by
  simpa only [W.path_zero] using ((W.axis p A).parallel_test _).mp (W.parallel p x a) t

omit [JTheory] in
lemma test_orth (m : Test A) (t) :
    dist (W.path p A t) (m.eval (W.L p)) ^ 2 =
      dist (W.path p A t) 0 ^ 2 + dist (m.eval (W.L p)) 0 ^ 2 := by
  let U := W.L p
  induction m with
  | zero A => simp
  | act e m ih =>
    rw [Test.eval, ← W.path_act p e, U.dist_act, U.dist_act_zero, U.dist_act_zero, ih]
  | shift m r ih =>
    rw [Test.eval, BTMetric.dist_shift_right_sq, BTMetric.dist_shift_left_sq,
      (W.path_centered p _ t).rk_eq, U.rk_zero, ih]
    ring
  | sum h m n ih jh =>
    apply mul_left_cancel₀ h.sum.dim_ne_zero
    rw [Test.eval, W.path_sum p h, mul_add, U.dist_sum_sq, U.dist_sum_zero_sq,
      U.dist_sum_zero_sq, ih, jh]
    ring

lemma test_shift (m : Test A) (x : S.sys p A) (t) :
    dist (W.w p x t) 0 ^ 2 - dist (W.w p x t) (m.eval (W.L p)) ^ 2 =
      dist (W.w p x 0) 0 ^ 2 - dist (W.w p x 0) (m.eval (W.L p)) ^ 2 := by
  have line_ := W.axis p A
  have mpar : GeoParallel (W.path p A) (m.eval (W.L p)) :=
    (W.test p m) ▸ W.parallel p _ _
  have zpar := line_.parallel 0
  have anchor := line_.dist_slide_sq zpar mpar 1
  rw [line_.slide_line, zero_add, W.test_orth, W.path_zero,
    dist_comm 0] at anchor
  have b : (titsEnd (W.path p A)).busemann 0 (m.eval (W.L p)) = 0 := by
    linarith only [anchor]
  rw [W.path_zero] at zpar
  have slideEq := W.shift_line p x 0 t
  rw [zero_add] at slideEq
  rw [← slideEq, line_.dist_slide_sq (W.parallel p x 0) zpar,
    line_.dist_slide_sq (W.parallel p x 0) mpar, ← Tits.busemann_add _ _ 0 (m.eval (W.L p)), b]
  ring

end Warm
end Axis
end OAI.NumberTheory.Langlands.LMS.ScreenProof
