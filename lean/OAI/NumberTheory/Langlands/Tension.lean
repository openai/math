module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.BTMetric.Interval

/-!
# Tension: amplitude across evaluations

The supremum-evaluation rank distance is lower semicontinuous
at arithmetic lattices. Thus any uniform bound on differences
passes to limits. This uses full support; individual evaluations
need not be continuous in lattice coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Filter Set
open scoped Topology

namespace BTMetric

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
  {x y : X} {t : ℝ}

lemma control_of_le (h : y ≤ x) (k : x ≤ shift y t) :
    dist x y ^ 2 ≤ t * (rk x - rk y) := by
  have p := dist_sq_add_le_of_le h k
  rw [dist_comm y x, dist_shift_right_sq, dist_shift_right_sq, dist_self] at p
  linarith

lemma control {o : X} (hx : x ∈ Icc (shift o (-t)) (shift o t))
    (hy : y ∈ Icc (shift o (-t)) (shift o t)) :
    dist x y ^ 2 ≤ (2 * t) * rdist x y := by
  rw [rdist_eq, ← dist_sup_inf x y]
  apply control_of_le (inf_le_left.trans le_sup_left)
  have u := shift_mono (le_inf hx.1 hy.1) (le_refl (2*t))
  rw [shift_shift, show -t + 2*t = t by ring] at u
  exact (sup_le hx.2 hy.2).trans u

end BTMetric

namespace ArithmeticIntersections.Arith.Place

variable {R : Arith} {v : R.Place} {A : R.Bundle}

namespace Eval

variable (e : v.Eval) (x y z : v.Lat A)

/-- Rank distance as evaluated. -/
def wobble := e.value (x ⊔ y) - e.value (x ⊓ y)

lemma wobble_nonneg : 0 ≤ e.wobble x y :=
  sub_nonneg.mpr (e.value_mono (inf_le_left.trans le_sup_left))

lemma wobble_symm : e.wobble x y = e.wobble y x := by
  unfold wobble
  rw [inf_comm x, sup_comm x]

lemma wobble_self : e.wobble x x = 0 := by simp [wobble]

lemma wobble_eq :
    e.wobble x y = (e.value x - e.value (x ⊓ y)) + (e.value y - e.value (y ⊓ x)) := by
  rw [inf_comm y, wobble]
  linarith [e.value_modular x y]

lemma wobble_triangle :
    e.wobble x z ≤ e.wobble x y + e.wobble y z := by
  have u := e.value_modular (x ⊓ y) (y ⊓ z)
  have i : (x ⊓ y) ⊓ (y ⊓ z) ≤ x ⊓ z := inf_le_inf inf_le_left inf_le_right
  have j : (x ⊓ y) ⊔ (y ⊓ z) ≤ y := sup_le inf_le_right inf_le_left
  rw [wobble_eq, wobble_eq, wobble_eq, inf_comm z x, inf_comm z y, inf_comm y x]
  linarith [e.value_mono i, e.value_mono j]

lemma wobble_abs : |e.value x - e.value y| ≤ e.wobble x y :=
  abs_sub_le_iff.mpr ⟨sub_le_sub (e.value_mono le_sup_left) (e.value_mono inf_le_right),
    sub_le_sub (e.value_mono le_sup_right) (e.value_mono inf_le_left)⟩

lemma continuous_wobble : Continuous fun e : v.Eval => e.wobble x y :=
  (continuous_value _).sub (continuous_value _)

end Eval

def Tension (c : ℝ) (x y : v.Lat A) : Prop :=
  ∀ e : v.Eval, e.wobble x y ≤ c

section

variable (x y : v.Lat A)

lemma integrable_wobble : Integrable (fun e => e.wobble x y) v.law :=
  (integrable_value _).sub (integrable_value _)

lemma integral_wobble : ∫ e, e.wobble x y ∂v.law = rdist x y := by
  unfold Eval.wobble
  rw [integral_sub (integrable_value _) (integrable_value _), integral_value, integral_value,
    rdist_eq]

end

namespace Tension

variable {c d : ℝ} {x y z : v.Lat A}

lemma mono (h : Tension c x y) (le : c ≤ d) : Tension d x y :=
  fun e => (h e).trans le

lemma symm (h : Tension c x y) : Tension c y x :=
  fun e => (e.wobble_symm ..).trans_le (h e)

lemma trans (h : Tension c x y) (k : Tension d y z) : Tension (c + d) x z :=
  fun e => (e.wobble_triangle ..).trans (add_le_add (h e) (k e))

lemma abs (h : Tension c x y) (e : v.Eval) :
    |e.value x - e.value y| ≤ c :=
  (e.wobble_abs ..).trans (h e)

lemma le (h : Tension c x y) : rdist x y ≤ c := by
  rw [← integral_wobble]
  simpa using (integral_mono (integrable_wobble x y) (integrable_const c) h)

lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {u w : ι → v.Lat A}
    (hx : Tendsto u l (𝓝 x)) (hy : Tendsto w l (𝓝 y))
    (h : ∀ᶠ i in l, Tension c (u i) (w i)) : Tension c x y := by
  intro e
  by_contra! t
  let f (e : v.Eval) := max (e.wobble x y - c) 0
  have hf : Integrable f v.law :=
    ((integrable_wobble ..).sub (integrable_const c)).sup (integrable_const 0)
  have ct : Continuous f :=
    ((Eval.continuous_wobble ..).sub continuous_const).max continuous_const
  have ne : f e ≠ 0 := ((sub_pos.mpr t).trans_le (le_max_left _ 0)).ne'
  have pos : 0 < ∫ e, f e ∂v.law :=
    integral_pos_of_integrable_nonneg_nonzero ct hf (fun _ => le_max_right ..) ne
  have b : Tendsto (fun i => rdist x (u i) + rdist (w i) y) l (𝓝 0) := by
    rw [show (0 : ℝ) = rdist x x + rdist y y by simp]
    exact (BTMetric.continuous_rdist.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hx)).add
        (BTMetric.continuous_rdist.continuousAt.tendsto.comp (hy.prodMk_nhds tendsto_const_nhds))
  obtain ⟨i, hi, hi'⟩ := (h.and (b.eventually (gt_mem_nhds pos))).exists
  apply hi'.not_ge
  rw [← integral_wobble, ← integral_wobble,
    ← integral_add (integrable_wobble ..) (integrable_wobble ..)]
  apply integral_mono hf ((integrable_wobble ..).add (integrable_wobble ..))
  intro e
  change max (e.wobble x y - c) 0 ≤ e.wobble x (u i) + e.wobble (w i) y
  apply max_le _ (add_nonneg (e.wobble_nonneg ..) (e.wobble_nonneg ..))
  linarith [e.wobble_triangle x (u i) y, e.wobble_triangle (u i) (w i) y, hi e]

lemma pt_le [LMS.RevalueAPI.{0}] {A : Row R.B} {x y : v.Lat A.bdl}
    (h : Tension c x y) (e : v.Eval) :
    rdist (e.pt x) (e.pt y) ≤ c / A.dim := by
  rw [rdist_eq, ← e.pt_sup, ← e.pt_inf, e.rank_pt, e.rank_pt, ← sub_div]
  exact div_le_div_of_nonneg_right (h e) A.dim_pos.le

end Tension

end ArithmeticIntersections.Arith.Place
end OAI.NumberTheory.Langlands
