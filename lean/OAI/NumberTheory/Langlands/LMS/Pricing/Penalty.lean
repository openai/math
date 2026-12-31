module

public import OAI.NumberTheory.Langlands.LMS.Solar.Flow
public import OAI.NumberTheory.Langlands.LMS.Pricing.Link
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Ray-square penalty

Two charges evaluated at the same base: their difference is robust
to bounded perturbations, up to the penalty

  squared distance of two ray endpoints / (twice run time).

It is important that this penalty is a score, in particular adds
under splitting. A norm (rather than squared norm) penalty would
not directly do.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

open _root_.Filter
open scoped Topology

private theorem charge_error {X : Type*} [MetricSpace X] [CAT0 X]
    (ξ η : Tits X) (z u : X) {t : ℝ} (ht : 0 < t) :
    ξ.busemann z u - η.busemann z u ≤
      dist (ξ.ray z t) (η.ray z t) ^ 2 / (2 * t) + dist z u ^ 2 / t := by
  have sub : ξ.Q z u t - η.Q z u t ≤
      (dist (ξ.ray z t) (η.ray z t) ^ 2 + dist z u ^ 2) / (2 * t) := by
    have quad := CAT0.quadrilateral z u (ξ.ray z t) (η.ray z t)
    rw [dist_comm z (ξ.ray ..), dist_comm z (η.ray ..),
      ξ.dist_ray_base z ht.le, η.dist_ray_base z ht.le] at quad
    rw [Tits.Q, Tits.Q, ← sub_div]
    exact div_le_div_of_nonneg_right
      (by linarith only [quad, sq_nonneg (dist z u - dist (ξ.ray z t) (η.ray z t))])
      (by positivity)
  rw [add_div] at sub
  rw [show dist z u ^ 2 / t = dist z u ^ 2 / (2 * t) + dist z u ^ 2 / (2 * t) by ring]
  linarith only [sub, ξ.busemann_le_Q z u ht, η.Q_le z u ht]

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {G L : LMS C} {A B : Row C}

abbrev Reward (G L : LMS C) := ∀ {A}, G A → L A → ℝ

variable (R : G.Solar L)

def swing (x y : G A) (z : L A) (t : ℝ) : ℝ :=
  dist (R.flow x z t) (R.flow y z t)

theorem swing_le (x y : G A) (z u : L A) (t : ℝ) :
    swing R x y u t ≤ swing R x y z t + 2 * dist z u := by
  apply (dist_triangle4 _ (R.flow x z t) (R.flow y z t) _).trans
  have hx := (R.dir x).ray_dist_le u z t
  rw [dist_comm u z] at hx
  unfold swing Solar.flow
  linarith only [hx, (R.dir y).ray_dist_le z u t]

def penalty (x y : G A) (z : L A) (t : ℝ) : ℝ :=
  swing R x y z t ^ 2 / (2 * t)

def Stable (f : Reward G L) : Prop :=
  ∀ {t}, 0 < t → ∀ {A} (x y : G A) (z u : L A),
    f x z - f y z - penalty R x y z t ≤ f x u - f y u + dist z u ^ 2 / t

theorem stable_J [G.Cone] [JTheory.{u}] : Stable R R.J := by
  intro t ht A x y z u
  simp only [R.laws.J_eq, penalty, swing, Solar.flow]
  linarith only [charge_error (R.dir x) (R.dir y) z u ht,
    (R.dir x).busemann_add 0 z u, (R.dir y).busemann_add 0 z u]

theorem Stable.sub {R} {f : Reward G L} (hf : Stable R f) (g : ∀ {A}, G A → ℝ) :
    Stable R (fun x z => g x - f x z) := by
  intro t ht A x y z u
  have eq : penalty R x y z t = penalty R y x z t := by
    unfold penalty swing
    rw [dist_comm]
  rw [eq]
  linarith only [hf ht y x z u]

/-- A path realizing a comparison. One wants the test trace (below)
to stay within bounded distance of that path. -/
structure Window (f : Reward G L) (x y : G A) (δ : ℝ) (z : ℝ → L A) : Prop where
  cmp : ∀ᶠ s in atTop, δ ≤ f x (z s) - f y (z s)
  small (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun s => swing R x y (z s) t) atTop (𝓝 0)

structure Trace (b : ∀ {A}, G A → L A) : Prop where
  sum {A B : Row C} (h : A.Same B) (m : G A) (n : G B) :
    b (G.sum h m n) = L.sum h (b m) (b n)
  mul {A B : Row C} (m : G A) (n : G B) : b (G.mul m n) = L.mul (b m) (b n)
  lip (r) (hr : 0 ≤ r) : ∃ r', ∀ {A} (m n : G A), dist m n ≤ r → dist (b m) (b n) ≤ r'

theorem trace_solar : Trace R.toFun :=
  ⟨R.map_sum, R.map_mul, fun r _ => ⟨r, fun m n h => (R.dist_le m n).trans h⟩⟩

variable {R} {f : Reward G L} {b : ∀ {A}, G A → L A}

def Trace.score (hb : Trace b) (flow : R.FlowLaws) (t : ℝ) : Score G where
  s x y m := penalty R x y (b m) t
  sum h x y z w m n _ _ := by
    unfold penalty swing
    rw [hb.sum, flow.sum, flow.sum, ← mul_div_assoc, dist_sum_sq, add_div,
      mul_div_assoc, mul_div_assoc]
  mul x y z m n _ _ := by
    unfold penalty swing
    rw [hb.mul, flow.mul, flow.mul, dist_mul_left]

private theorem pen_bound {x y : G A} {z : L A} {t K : ℝ} (ht : 0 ≤ t)
    (h : swing R x y z t ≤ K) :
    penalty R x y z t ≤ K ^ 2 / (2 * t) :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg h _) (by positivity)

private theorem stable_emit (hf : Stable R f) {x y : G A} {z u : L A}
    {t ε K : ℝ} (ht : 0 < t) (hd : dist z u ≤ K) (he : K ^ 2 / t ≤ ε) :
    f x z - f y z - penalty R x y z t ≤ f x u - f y u + ε :=
  (hf ht ..).trans <| add_le_add le_rfl ((div_le_div_of_nonneg_right
    (pow_le_pow_left₀ dist_nonneg hd _) ht.le).trans he)

theorem Window.survives {h : A.Same B} {x y : G h.sum} {p : G h.sum → ℝ} {z}
    (hw : Window R f x y (p x - p y) z) (flow : R.FlowLaws) (hf : Stable R f)
    (hb : Trace b)
    (near : ∃ K, ∀ᶠ s in atTop, dist (z s) (b (tick h (-s))) ≤ K) :
    Survives h x y (fun x m => f x (b m)) p := by
  intro r hr ε he
  obtain ⟨K, hk⟩ := near
  obtain ⟨r', hr'⟩ := hb.lip r hr
  obtain ⟨t, ht, err1, err2⟩ : ∃ t, 0 < t ∧ r' ^ 2 / t ≤ ε ∧
      1 ^ 2 / (2 * t) + (1 + 2 * K) ^ 2 / (2 * t) + K ^ 2 / t ≤ ε := by
    have large (M : ℝ) : ∀ᶠ t in atTop, M / t ≤ ε := by
      filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (M / ε)] with t ht hm
      exact (div_le_iff₀ ht).mpr ((div_le_iff₀' he).mp hm)
    simp only [show ∀ t : ℝ, 1 ^ 2 / (2 * t) + (1 + 2 * K) ^ 2 / (2 * t) + K ^ 2 / t =
      (1 / 2 + (1 + 2 * K) ^ 2 / 2 + K ^ 2) / t by intro; ring]
    exact ((eventually_gt_atTop 0).and ((large _).and (large _))).exists
  refine ⟨hb.score flow t, ?_, ?_, ?_⟩
  · exact ⟨_, fun _ => pen_bound ht.le ((R.dir x).dist_ray_le (R.dir y) _ ht.le)⟩
  · intro A u v m n hmn
    exact stable_emit hf ht (hr' m n hmn) err1
  · filter_upwards [hk, hw.cmp, (hw.small t ht.le).eventually (ge_mem_nhds zero_lt_one)]
      with s hd gap h1
    change swing R x y _ t ≤ 1 at h1
    have h2 := (swing_le R x y _ _ t).trans
      (add_le_add h1 (mul_le_mul_of_nonneg_left hd (by norm_num)))
    have loss := stable_emit hf (x := x) (y := y) ht hd le_rfl
    simp only [Trace.score]
    linarith only [pen_bound ht.le h1, pen_bound ht.le h2, gap, loss, err2]

end OAI.NumberTheory.Langlands.LMS.Pricing
