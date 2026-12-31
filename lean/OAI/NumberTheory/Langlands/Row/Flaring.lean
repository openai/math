module

public import OAI.NumberTheory.Langlands.Row.RowFlareLaw
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTMetric

/-!
A positive-expression calculus on `FB.system`. Record an expression's generic
velocity flag by exact upper bound and asymptotic equality.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Row

open CategoryTheory.Langlands
open Filter Topology
universe u
variable [GenericKit.{u}] [VelocityKit.{u}] [LMS.CompletionTheory.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable (A : Row (FB C))


open FB

abbrev Burst := Score2 (Sb (gen C A.obj))

variable {A} {B : Row (FB C)}

structure Flaring (x : ℝ → system C A) (s : A.Burst) : Prop where
  le {t : ℝ} : 0 < t → x t ≤ A.flare s t
  close : Tendsto (fun t => dist (x t) (A.flare s t) / t) atTop (𝓝 0)

namespace Flaring

variable {x x' : ℝ → system C A} {s s' : A.Burst}

lemma refl (s : A.Burst) : Flaring (A.flare s) s where
  le _ := le_rfl
  close := by simp

lemma act (hx : Flaring x s) (i : A.Iso B) (r : B.Burst)
    (h : ∀ u a, ((gen C).iso i.toIsoA).hom a ∈ r.ge u ↔ a ∈ s.ge u) :
    Flaring (fun t => (system C).act i (x t)) r where
  le ht := by
    rw [flare_act s i r h ht]; exact (system C).act_mono _ (hx.le ht)
  close := by
    refine hx.close.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [flare_act s i r h ht, (system C).dist_act]

lemma sum (hx : Flaring x s) {y : ℝ → system C B} {z}
    (hy : Flaring y z) (h : A.Same B) :
    Flaring (fun t => (system C).sum h (x t) (y t)) (s.prod z) where
  le ht := by
    rw [flare_sum s h z ht]
    exact (system C).sum_mono h (hx.le ht) (hy.le ht)
  close := by
    have hc := hx.close.add hy.close
    rw [add_zero] at hc
    refine squeeze_zero' ((eventually_ge_atTop 0).mono fun _ ht => div_nonneg dist_nonneg ht) ?_ hc
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [flare_sum s h z ht, ← add_div]
    exact div_le_div_of_nonneg_right ((system C).dist_sum_le .. |>.trans
      (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg))) ht.le

lemma sup (hx : Flaring x s) (hy : Flaring x' s') :
    Flaring (fun t => x t ⊔ x' t) (s ⊔ s') where
  le ht := sup_le ((hx.le ht).trans (A.flare_mono _ le_sup_left))
    ((hy.le ht).trans (A.flare_mono _ le_sup_right))
  close := by
    have hc := (hx.close.add hy.close).add (A.joint_flare s s')
    simp only [add_zero] at hc
    refine squeeze_zero' ((eventually_ge_atTop 0).mono fun _ ht => div_nonneg dist_nonneg ht) ?_ hc
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ ht.le
    refine (dist_triangle4 _ (A.flare s t ⊔ x' t) _ _).trans
      (add_le_add (add_le_add (BTMetric.dist_sup_right_le ..) ?_) le_rfl)
    simp only [sup_comm (A.flare s t)]
    exact BTMetric.dist_sup_right_le ..

lemma upper (hx : Flaring x s) {t} (ht : 0 < t) :
    A.dim * rk (x t) ≤ t * s.mean := by
  rw [← rk_flare _ _ ht.le]
  exact mul_le_mul_of_nonneg_left (rk_mono (hx.le ht)) A.dim_pos.le

lemma val (hx : Flaring x s) :
    Tendsto (fun t => A.dim * rk (x t) / t) atTop (𝓝 s.mean) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := hx.close.const_mul A.dim
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [eventually_gt_atTop 0] with t ht
  have r : s.mean = A.dim * rk (A.flare s t) / t := by
    rw [rk_flare _ _ ht.le]; field_simp
  rw [r, Real.dist_eq, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_pos ht, abs_of_pos A.dim_pos, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ A.dim_pos.le
  apply div_le_div_of_nonneg_right _ ht.le
  simpa [(system C).mass] using BTMetric.abs_rk_sub_le_dist (x t) (A.flare s t)

end Flaring
end OAI.NumberTheory.Langlands.Row
